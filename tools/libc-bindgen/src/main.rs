#![feature(rustc_private)]

extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as FmtWrite;
use std::fs;
use std::path::PathBuf;

use clap::Parser;
use rustc_driver::{compiler_entrypoint, Compilation};
use rustc_hir::def_id::DefId;
use rustc_hir::{self as hir, Expr, ExprKind};
use rustc_interface::interface::Compiler;
use rustc_middle::mir::ConstValue;
use rustc_middle::ty::{self, TyCtxt};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ItemKind {
    TypeAlias,
    Enum,
    Struct,
    Union,
    Const,
    ExternFn,
    ExternStatic,
    Fn,
}

#[derive(Debug, Clone)]
struct CollectedItem {
    name: String,
    kind: ItemKind,
    /// Full .alu text for the item (no cfg guard, no trailing newline).
    text: String,
}

#[derive(Debug, Clone)]
struct TargetInfo {
    arch: String,
    os: String,
    env: String,
}

impl TargetInfo {
    fn get_prop(&self, prop: &str) -> &str {
        match prop {
            "target_arch" => &self.arch,
            "target_os" => &self.os,
            "target_env" => &self.env,
            _ => unreachable!(),
        }
    }
}

struct ItemCollector {
    items: Vec<CollectedItem>,
    target_info: Option<TargetInfo>,
}

/// Names that conflict between value and type namespaces get renamed with _t suffix.
/// This map holds: original_name -> renamed_name for types that need renaming.
type Renames = HashMap<String, String>;

/// Build the set of all type names as they appear in the output (after renaming).
fn build_all_type_names(type_names: &HashSet<String>, renames: &Renames) -> HashSet<String> {
    type_names
        .iter()
        .map(|n| resolve_name(n, renames))
        .collect()
}

/// The names of types of `core::ffi` (`c_int` and the like) that the crate passes on, and what they
/// are on this target.
fn reexported_aliases(tcx: TyCtxt<'_>, tree: &hir::UseTree, out: &mut Vec<(String, String)>) {
    match tree.kind {
        hir::UseKind::Single(ident) => {
            let Some(hir::def::Res::Def(hir::def::DefKind::TyAlias, def_id)) =
                tree.prefix.res.type_ns
            else {
                return;
            };
            let ty = tcx.type_of(def_id).skip_binder();
            if !def_id.is_local() && (ty.is_integral() || ty.is_floating_point()) {
                out.push((ident.as_str().to_string(), ty.to_string()));
            }
        }
        hir::UseKind::Nested { items } => {
            for (tree, _, _) in items {
                reexported_aliases(tcx, tree, out);
            }
        }
        hir::UseKind::Glob => {}
    }
}

/// Whether a field is only there for Rust: `()` for structs that may get more of them, and
/// `PhantomData`.
fn is_marker(ty: ty::Ty<'_>) -> bool {
    ty.is_unit() || ty.is_phantom_data()
}

/// First pass: collect all names to detect conflicts.
fn collect_names(
    tcx: TyCtxt<'_>,
    seen: &mut HashSet<DefId>,
    item: &rustc_hir::Item,
    value_names: &mut HashSet<String>,
    type_names: &mut HashSet<String>,
) {
    use rustc_hir::ItemKind as HIRItemKind;
    match &item.kind {
        HIRItemKind::Use(tree) => {
            let mut aliases = Vec::new();
            reexported_aliases(tcx, tree, &mut aliases);
            type_names.extend(aliases.into_iter().map(|(name, _)| name));
        }
        HIRItemKind::Mod(_ident, module) => {
            for &item_id in module.item_ids {
                let child = tcx.hir_item(item_id);
                collect_names(tcx, seen, child, value_names, type_names);
            }
        }
        HIRItemKind::ForeignMod { abi: _, items } => {
            for &foreign_item_id in *items {
                let foreign_item = tcx.hir_foreign_item(foreign_item_id);
                let def_id = foreign_item.owner_id.def_id.to_def_id();
                if seen.insert(def_id) {
                    match &foreign_item.kind {
                        rustc_hir::ForeignItemKind::Fn(..) => {
                            value_names.insert(foreign_item.ident.as_str().to_string());
                        }
                        rustc_hir::ForeignItemKind::Static(..) => {
                            value_names.insert(foreign_item.ident.as_str().to_string());
                        }
                        rustc_hir::ForeignItemKind::Type => {
                            type_names.insert(foreign_item.ident.as_str().to_string());
                        }
                    }
                }
            }
        }
        _ => {
            let def_id = item.owner_id.def_id.to_def_id();
            if !seen.insert(def_id) {
                return;
            }
            match &item.kind {
                HIRItemKind::TyAlias(ident, ..) => {
                    type_names.insert(ident.as_str().to_string());
                }
                HIRItemKind::Struct(ident, ..) => {
                    if ident.as_str() != "Padding" {
                        type_names.insert(ident.as_str().to_string());
                    }
                }
                HIRItemKind::Union(ident, ..) => {
                    type_names.insert(ident.as_str().to_string());
                }
                HIRItemKind::Enum(ident, _, enum_def) => {
                    if enum_def.variants.is_empty() {
                        type_names.insert(ident.as_str().to_string());
                    }
                }
                HIRItemKind::Const(ident, ..) | HIRItemKind::Static(_, ident, ..) => {
                    value_names.insert(ident.as_str().to_string());
                }
                HIRItemKind::Fn { ident, .. } => {
                    value_names.insert(ident.as_str().to_string());
                }
                _ => {}
            }
        }
    }
}

/// Build rename map: for each type name that conflicts with a value name, rename to name_t.
fn build_renames(value_names: &HashSet<String>, type_names: &HashSet<String>) -> Renames {
    let mut renames = HashMap::new();
    for name in type_names {
        if value_names.contains(name) {
            renames.insert(name.clone(), format!("{}_t", name));
        }
    }
    renames
}

/// Resolve a type name, applying renames if needed.
fn resolve_name(name: &str, renames: &Renames) -> String {
    if let Some(renamed) = renames.get(name) {
        renamed.clone()
    } else {
        name.to_string()
    }
}

/// Format a HIR type as .alu syntax.
fn format_ty(tcx: TyCtxt<'_>, renames: &Renames, ty: &rustc_hir::Ty) -> String {
    use rustc_hir::TyKind;
    match &ty.kind {
        TyKind::Ptr(inner, mutbl) | TyKind::Ref(_, inner, mutbl) => {
            let inner = format_ty(tcx, renames, inner);
            match mutbl {
                rustc_hir::Mutability::Mut => format!("&mut {}", inner),
                rustc_hir::Mutability::Not => format!("&{}", inner),
            }
        }
        TyKind::Slice(inner) => format!("[{}]", format_ty(tcx, renames, inner)),
        TyKind::Array(inner, len) => {
            let inner_str = format_ty(tcx, renames, inner);
            let len_str = format_const_arg(tcx, renames, len);
            format!("[{}; {}]", inner_str, len_str)
        }
        TyKind::FnPtr(fn_ptr_ty) => {
            let decl = fn_ptr_ty.decl;
            let params: Vec<String> = decl
                .inputs
                .iter()
                .map(|t| format_ty(tcx, renames, t))
                .collect();
            let ret = format_fn_ret(tcx, renames, &decl.output);
            format!("fn({}){}", params.join(", "), ret)
        }
        TyKind::Never => "!".to_string(),
        TyKind::Tup([]) => "()".to_string(),
        TyKind::Tup(tys) => {
            let parts: Vec<String> = tys.iter().map(|t| format_ty(tcx, renames, t)).collect();
            format!("({})", parts.join(", "))
        }
        TyKind::Path(qpath) => format_qpath(tcx, renames, qpath, false),
        _ => "/* unknown type */".to_string(),
    }
}

/// Format generic args from a path segment (e.g., `<T, U>`).
/// If `turbofish` is true, uses `::<T>` syntax (for expressions); otherwise `<T>` (for types).
fn format_segment_generic_args(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    seg: &rustc_hir::PathSegment,
    turbofish: bool,
) -> String {
    if let Some(args) = seg.args {
        let type_args: Vec<String> = args
            .args
            .iter()
            .filter_map(|arg| {
                if let rustc_hir::GenericArg::Type(ty) = arg {
                    Some(format_ty(tcx, renames, ty.as_unambig_ty()))
                } else {
                    None
                }
            })
            .collect();
        if !type_args.is_empty() {
            return if turbofish {
                format!("::<{}>", type_args.join(", "))
            } else {
                format!("<{}>", type_args.join(", "))
            };
        }
    }
    String::new()
}

/// Format a QPath to get the type/value name.
/// `turbofish`: if true, generic args use `::<T>` syntax (expression context).
fn format_qpath(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    qpath: &rustc_hir::QPath,
    turbofish: bool,
) -> String {
    match qpath {
        rustc_hir::QPath::Resolved(_, path) => {
            if let Some(seg) = path.segments.last() {
                let name = seg.ident.as_str();
                // Padding<T> / MaybeUninit<T> / Option<T> → just T
                // (Option only wraps fn ptrs in libc; Alumina fn ptrs are nullable)
                if name == "Padding" || name == "MaybeUninit" || name == "Option" {
                    if let Some(args) = seg.args {
                        for arg in args.args {
                            if let rustc_hir::GenericArg::Type(ty) = arg {
                                return format_ty(tcx, renames, ty.as_unambig_ty());
                            }
                        }
                    }
                }
                // Only apply type renames in type context (turbofish=false).
                // In expression context (turbofish=true), paths refer to values.
                let base = resolve_primitive(name).unwrap_or_else(|| {
                    if turbofish {
                        name.to_string()
                    } else {
                        resolve_name(name, renames)
                    }
                });
                let generic_str = format_segment_generic_args(tcx, renames, seg, turbofish);
                format!("{}{}", base, generic_str)
            } else {
                "/* unknown path */".to_string()
            }
        }
        rustc_hir::QPath::TypeRelative(ty, seg) => {
            let ty_str = format_ty(tcx, renames, ty);
            // Padding::uninit() / MaybeUninit::uninit() → uninitialized
            if (ty_str == "Padding" || ty_str == "MaybeUninit") && seg.ident.as_str() == "uninit" {
                return "uninitialized".to_string();
            }
            // `usize::MAX`
            let is_primitive = matches!(
                ty.kind,
                hir::TyKind::Path(hir::QPath::Resolved(_, path)) if matches!(path.res, hir::def::Res::PrimTy(_))
            );
            match seg.ident.as_str() {
                "MAX" if is_primitive => return format!("{}::max_value()", ty_str),
                "MIN" if is_primitive => return format!("{}::min_value()", ty_str),
                _ => {}
            }
            let generic_str = format_segment_generic_args(tcx, renames, seg, turbofish);
            format!("{}::{}{}", ty_str, seg.ident, generic_str)
        }
    }
}

/// Check if a HIR type contains any inferred (`_`) parts.
fn ty_contains_infer(ty: &rustc_hir::Ty) -> bool {
    use rustc_hir::TyKind;
    match &ty.kind {
        TyKind::Infer(()) => true,
        TyKind::Ptr(inner, _) | TyKind::Ref(_, inner, _) => ty_contains_infer(inner),
        TyKind::Slice(inner) => ty_contains_infer(inner),
        TyKind::Array(inner, _) => ty_contains_infer(inner),
        _ => false,
    }
}

fn resolve_primitive(name: &str) -> Option<String> {
    match name {
        "i8" | "i16" | "i32" | "i64" | "i128" | "u8" | "u16" | "u32" | "u64" | "u128" | "f32"
        | "f64" | "bool" | "usize" | "isize" => Some(name.to_string()),
        _ => None,
    }
}

/// Format a function return type.
fn format_fn_ret(tcx: TyCtxt<'_>, renames: &Renames, output: &rustc_hir::FnRetTy) -> String {
    match output {
        rustc_hir::FnRetTy::DefaultReturn(_) => String::new(),
        rustc_hir::FnRetTy::Return(ty) => format!(" -> {}", format_ty(tcx, renames, ty)),
    }
}

/// Format a const arg (used in array lengths).
fn format_const_arg(tcx: TyCtxt<'_>, renames: &Renames, c: &rustc_hir::ConstArg) -> String {
    use rustc_hir::ConstArgKind;
    match &c.kind {
        ConstArgKind::Anon(anon) => {
            let def_id = anon.def_id.to_def_id();
            if let Ok(ConstValue::Scalar(scalar)) = tcx.const_eval_poly(def_id) {
                if let Ok(si) = scalar.try_to_scalar_int() {
                    return format!("{}", si.to_uint(si.size()));
                }
            }
            format_anon_const_expr(tcx, renames, anon)
        }
        ConstArgKind::Path(qpath) => format_qpath(tcx, renames, qpath, false),
        _ => "/* const */".to_string(),
    }
}

/// Try to format an anonymous const expression from its HIR body.
fn format_anon_const_expr(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    anon: &rustc_hir::AnonConst,
) -> String {
    let body = tcx.hir_body(anon.body);
    format_expr(tcx, renames, body.value)
}

/// Format a HIR expression as .alu syntax (for const expressions in array lengths etc.).
/// Falls back to `/* expr */` for unsupported expressions.
fn format_expr(tcx: TyCtxt<'_>, renames: &Renames, expr: &rustc_hir::Expr) -> String {
    let empty = HashSet::new();
    try_format_expr(tcx, renames, &empty, expr).unwrap_or_else(|_| "/* expr */".to_string())
}

/// The address that `!0`, `-1` and similar are, which Rust infers to be integers as large as one.
fn literal_address(expr: &Expr<'_>) -> Option<String> {
    // (`1 as *mut c_void`: likewise.)
    if let ExprKind::Lit(lit) = &expr.kind {
        return match lit.node {
            rustc_ast::LitKind::Int(value, _) => Some(format!("{}usize", value)),
            _ => None,
        };
    }
    let ExprKind::Unary(op, operand) = &expr.kind else {
        return None;
    };
    let ExprKind::Lit(lit) = &operand.kind else {
        return None;
    };
    let rustc_ast::LitKind::Int(value, _) = lit.node else {
        return None;
    };
    match op {
        hir::UnOp::Not => Some(format!("~({}usize)", value)),
        hir::UnOp::Neg => Some(format!("-({}isize) as usize", value)),
        _ => None,
    }
}

/// Whether a function is the constructor of a tuple struct.
fn is_tuple_struct(func: &Expr<'_>) -> bool {
    use hir::def::{CtorKind, CtorOf, DefKind, Res};
    matches!(
        &func.kind,
        ExprKind::Path(hir::QPath::Resolved(_, path))
            if matches!(path.res, Res::Def(DefKind::Ctor(CtorOf::Struct, CtorKind::Fn), _))
    )
}

/// Try to format a HIR expression as .alu syntax. Returns Err for unsupported expressions.
fn try_format_expr(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    expr: &rustc_hir::Expr,
) -> Result<String, ()> {
    use rustc_hir::ExprKind;
    match &expr.kind {
        ExprKind::Lit(lit) => {
            use rustc_ast::LitKind;
            match &lit.node {
                LitKind::Int(n, _) => Ok(format!("{}", n)),
                LitKind::Float(sym, _) => Ok(sym.to_string()),
                LitKind::Bool(b) => Ok(format!("{}", b)),
                _ => Err(()),
            }
        }
        ExprKind::Unary(op, inner) => {
            let inner_str = try_format_expr(tcx, renames, all_type_names, inner)?;
            match op {
                rustc_hir::UnOp::Neg => Ok(format!("-({})", inner_str)),
                // (All of them are of integers.)
                rustc_hir::UnOp::Not => Ok(format!("~({})", inner_str)),
                rustc_hir::UnOp::Deref => Ok(format!("(*{})", inner_str)),
            }
        }
        ExprKind::Binary(op, lhs, rhs) => {
            let lhs_str = try_format_expr(tcx, renames, all_type_names, lhs)?;
            let rhs_str = try_format_expr(tcx, renames, all_type_names, rhs)?;
            let op_str = match op.node {
                rustc_hir::BinOpKind::Add => "+",
                rustc_hir::BinOpKind::Sub => "-",
                rustc_hir::BinOpKind::Mul => "*",
                rustc_hir::BinOpKind::Div => "/",
                rustc_hir::BinOpKind::Rem => "%",
                rustc_hir::BinOpKind::BitAnd => "&",
                rustc_hir::BinOpKind::BitOr => "|",
                rustc_hir::BinOpKind::BitXor => "^",
                rustc_hir::BinOpKind::Shl => "<<",
                rustc_hir::BinOpKind::Shr => ">>",
                rustc_hir::BinOpKind::Eq => "==",
                rustc_hir::BinOpKind::Ne => "!=",
                rustc_hir::BinOpKind::Lt => "<",
                rustc_hir::BinOpKind::Le => "<=",
                rustc_hir::BinOpKind::Gt => ">",
                rustc_hir::BinOpKind::Ge => ">=",
                rustc_hir::BinOpKind::And => "&&",
                rustc_hir::BinOpKind::Or => "||",
            };
            Ok(format!("({} {} {})", lhs_str, op_str, rhs_str))
        }
        ExprKind::Cast(inner, ty) => {
            let inner_str = try_format_expr(tcx, renames, all_type_names, inner)?;
            if ty_contains_infer(ty) {
                Ok(format!("std::util::cast({})", inner_str))
            } else if let (hir::TyKind::Ptr(..), Some(address)) = (&ty.kind, literal_address(inner))
            {
                // (`!0 as *mut c_void`: only a `usize` can become a pointer.)
                Ok(format!("({} as {})", address, format_ty(tcx, renames, ty)))
            } else {
                Ok(format!(
                    "({} as {})",
                    inner_str,
                    format_ty(tcx, renames, ty)
                ))
            }
        }
        ExprKind::Path(qpath) => {
            let name = format_qpath(tcx, renames, qpath, true);
            let is_local = matches!(
                qpath,
                hir::QPath::Resolved(_, path) if matches!(path.res, hir::def::Res::Local(_))
            );
            // (Renamed where it is declared too.)
            Ok(if is_local {
                format_name(all_type_names, &name)
            } else {
                name
            })
        }
        ExprKind::Block(block, _) => {
            if block.stmts.is_empty() {
                if let Some(expr) = &block.expr {
                    return try_format_expr(tcx, renames, all_type_names, expr);
                }
                return Ok("()".to_string());
            }
            // Multi-statement block as inline expression
            let mut parts = Vec::new();
            for stmt in block.stmts.iter().filter(|s| !is_assertion(s)) {
                parts.push(try_format_stmt(tcx, renames, all_type_names, stmt)?);
            }
            if let Some(tail) = &block.expr {
                parts.push(try_format_expr(tcx, renames, all_type_names, tail)?);
            }
            Ok(format!("{{ {} }}", parts.join(" ")))
        }
        ExprKind::If(cond, then_expr, else_opt) => {
            let cond_str = try_format_expr(tcx, renames, all_type_names, cond)?;
            let then_str = try_format_expr(tcx, renames, all_type_names, then_expr)?;
            if let Some(else_expr) = else_opt {
                let else_str = try_format_expr(tcx, renames, all_type_names, else_expr)?;
                Ok(format!(
                    "if {} {{ {} }} else {{ {} }}",
                    cond_str, then_str, else_str
                ))
            } else {
                Ok(format!("if {} {{ {} }}", cond_str, then_str))
            }
        }
        ExprKind::Call(func, args) if is_tuple_struct(func) => {
            let ExprKind::Path(qpath) = &func.kind else {
                return Err(());
            };
            let fields: Result<Vec<_>, _> = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let value = try_format_expr(tcx, renames, all_type_names, a)?;
                    Ok(format!("_{}: {}", i, value))
                })
                .collect();
            let name = format_qpath(tcx, renames, qpath, false);
            Ok(format!("{} {{ {} }}", name, fields?.join(", ")))
        }
        ExprKind::Call(func, args) => {
            let func_str = try_format_expr(tcx, renames, all_type_names, func)?;
            if let ("Padding::new", [value]) = (func_str.as_str(), args) {
                return try_format_expr(tcx, renames, all_type_names, value);
            }
            let args_str: Result<Vec<_>, _> = args
                .iter()
                .map(|a| try_format_expr(tcx, renames, all_type_names, a))
                .collect();
            Ok(format!("{}({})", func_str, args_str?.join(", ")))
        }
        // Those of pointers (and `as_ptr` of arrays).
        ExprKind::MethodCall(method, receiver, args, _) => {
            let receiver = try_format_expr(tcx, renames, all_type_names, receiver)?;
            match (method.ident.as_str(), args) {
                ("cast", []) => Ok(format!("std::util::cast({})", receiver)),
                ("is_null", []) => Ok(format!("({} == null)", receiver)),
                ("as_ptr", []) => Ok(format!("&{}[0]", receiver)),
                ("add" | "offset", [count]) => {
                    let count = try_format_expr(tcx, renames, all_type_names, count)?;
                    Ok(format!("({} + {})", receiver, count))
                }
                _ => Err(()),
            }
        }
        ExprKind::Struct(qpath, fields, base) => {
            if !matches!(base, rustc_hir::StructTailExpr::None) {
                return Err(()); // `..base` not supported
            }
            let name = format_qpath(tcx, renames, qpath, false);
            let fields_str: Result<Vec<_>, _> = fields
                .iter()
                .filter(|f| !matches!(f.expr.kind, ExprKind::Tup([])))
                .map(|f| {
                    let val = try_format_expr(tcx, renames, all_type_names, f.expr)?;
                    let field_name = format_name(all_type_names, f.ident.as_str());
                    Ok(format!("{}: {}", field_name, val))
                })
                .collect();
            Ok(format!("{} {{ {} }}", name, fields_str?.join(", ")))
        }
        ExprKind::Array(exprs) => {
            let elems: Result<Vec<_>, _> = exprs
                .iter()
                .map(|e| try_format_expr(tcx, renames, all_type_names, e))
                .collect();
            Ok(format!("[{}]", elems?.join(", ")))
        }
        ExprKind::Repeat(inner, count) => {
            let inner_str = try_format_expr(tcx, renames, all_type_names, inner)?;
            // Alumina doesn't support [expr; N] syntax, spell it out
            if let rustc_hir::ConstArgKind::Anon(anon) = &count.kind {
                let def_id = anon.def_id.to_def_id();
                if let Ok(ConstValue::Scalar(scalar)) = tcx.const_eval_poly(def_id) {
                    if let Ok(si) = scalar.try_to_scalar_int() {
                        let n = si.to_uint(si.size()) as usize;
                        let elems = vec![inner_str; n];
                        return Ok(format!("[{}]", elems.join(", ")));
                    }
                }
            }
            Err(()) // Can't determine repeat count
        }
        ExprKind::Ret(Some(inner)) => {
            let inner_str = try_format_expr(tcx, renames, all_type_names, inner)?;
            Ok(format!("return {}", inner_str))
        }
        ExprKind::Ret(None) => Ok("return".to_string()),
        ExprKind::DropTemps(inner) => try_format_expr(tcx, renames, all_type_names, inner),
        ExprKind::Field(inner, ident) => {
            let inner_str = try_format_expr(tcx, renames, all_type_names, inner)?;
            Ok(format!("{}.{}", inner_str, ident))
        }
        ExprKind::Index(arr, idx, _) => {
            let arr_str = try_format_expr(tcx, renames, all_type_names, arr)?;
            let idx_str = try_format_expr(tcx, renames, all_type_names, idx)?;
            Ok(format!("{}[{}]", arr_str, idx_str))
        }
        ExprKind::Assign(lhs, rhs, _) => {
            let lhs_str = try_format_expr(tcx, renames, all_type_names, lhs)?;
            let rhs_str = try_format_expr(tcx, renames, all_type_names, rhs)?;
            Ok(format!("{} = {}", lhs_str, rhs_str))
        }
        ExprKind::AssignOp(op, lhs, rhs) => {
            let lhs_str = try_format_expr(tcx, renames, all_type_names, lhs)?;
            let rhs_str = try_format_expr(tcx, renames, all_type_names, rhs)?;
            Ok(format!("{} {} {}", lhs_str, op.node.as_str(), rhs_str))
        }
        ExprKind::AddrOf(_, _mutbl, inner) => {
            let inner_str = try_format_expr(tcx, renames, all_type_names, inner)?;
            Ok(format!("&{}", inner_str))
        }
        ExprKind::Tup(exprs) => {
            let parts: Result<Vec<_>, _> = exprs
                .iter()
                .map(|e| try_format_expr(tcx, renames, all_type_names, e))
                .collect();
            Ok(format!("({})", parts?.join(", ")))
        }
        _ => Err(()),
    }
}

/// Try to format a pattern.
fn try_format_pat(pat: &rustc_hir::Pat) -> Result<String, ()> {
    match &pat.kind {
        rustc_hir::PatKind::Binding(_, _, ident, _) => Ok(ident.as_str().to_string()),
        rustc_hir::PatKind::Wild => Ok("_".to_string()),
        _ => Err(()),
    }
}

/// Whether a statement is an `assert!`. (Those in the crate are about its own constants.)
fn is_assertion(stmt: &hir::Stmt) -> bool {
    let (hir::StmtKind::Expr(expr) | hir::StmtKind::Semi(expr)) = &stmt.kind else {
        return false;
    };
    matches!(
        expr.span.ctxt().outer_expn_data().kind,
        rustc_span::ExpnKind::Macro(_, name) if matches!(name.as_str(), "assert" | "debug_assert")
    )
}

/// Try to format a statement.
fn try_format_stmt(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    stmt: &rustc_hir::Stmt,
) -> Result<String, ()> {
    use rustc_hir::StmtKind;
    match &stmt.kind {
        StmtKind::Let(local) => {
            let pat = format_name(all_type_names, &try_format_pat(local.pat)?);
            let init = local
                .init
                .as_ref()
                .map(|e| try_format_expr(tcx, renames, all_type_names, e))
                .transpose()?;
            let ty_ann = local
                .ty
                .map(|t| format_ty(tcx, renames, t))
                // (`let mut major = 0;`: what it is depends on what follows, here and in Alumina,
                // but not always in the same way.)
                .or_else(|| {
                    let ty = tcx
                        .typeck(local.hir_id.owner.def_id)
                        .node_type(local.pat.hir_id);
                    let is_literal = matches!(local.init?.kind, ExprKind::Lit(_));
                    (is_literal && ty.is_integral()).then(|| ty.to_string())
                })
                .map(|t| format!(": {}", t))
                .unwrap_or_default();
            if let Some(init) = init {
                Ok(format!("let {}{} = {};", pat, ty_ann, init))
            } else {
                Ok(format!("let {}{};", pat, ty_ann))
            }
        }
        StmtKind::Expr(expr) => try_format_expr(tcx, renames, all_type_names, expr),
        StmtKind::Semi(expr) => {
            let s = try_format_expr(tcx, renames, all_type_names, expr)?;
            Ok(format!("{};", s))
        }
        _ => Err(()),
    }
}

/// Try to format a function body. Returns the indented body lines.
fn try_format_fn_body(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    expr: &rustc_hir::Expr,
) -> Result<String, ()> {
    use rustc_hir::ExprKind;
    match &expr.kind {
        ExprKind::Block(block, _) => {
            let mut lines = Vec::new();
            for stmt in block.stmts.iter().filter(|s| !is_assertion(s)) {
                lines.push(format!(
                    "    {}",
                    try_format_stmt(tcx, renames, all_type_names, stmt)?
                ));
            }
            if let Some(tail) = &block.expr {
                lines.push(format!(
                    "    {}",
                    try_format_expr(tcx, renames, all_type_names, tail)?
                ));
            }
            Ok(lines.join("\n"))
        }
        _ => Ok(format!(
            "    {}",
            try_format_expr(tcx, renames, all_type_names, expr)?
        )),
    }
}

/// Try to evaluate a constant and format it as a string.
fn eval_const(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    def_id: DefId,
) -> Option<String> {
    let result = tcx.const_eval_poly(def_id).ok()?;
    format_const_value(
        tcx,
        renames,
        all_type_names,
        result,
        tcx.type_of(def_id).skip_binder(),
    )
}

/// Format a value: a number, or a struct or an array of them.
fn format_const_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    value: ConstValue,
    ty: ty::Ty<'tcx>,
) -> Option<String> {
    let is_struct = matches!(ty.kind(), ty::Adt(def, _) if def.is_struct());
    if !is_struct && !ty.is_array() {
        return match value {
            ConstValue::Scalar(scalar) => format_scalar(scalar, ty),
            _ => None,
        };
    }

    let constant = tcx.try_destructure_mir_constant_for_user_output(value, ty)?;
    let values = constant.fields.iter().map(|&(value, ty)| (value, ty));
    let ty::Adt(def, _) = ty.kind() else {
        let elems: Option<Vec<_>> = values
            .map(|(value, ty)| format_const_value(tcx, renames, all_type_names, value, ty))
            .collect();
        return Some(format!("[{}]", elems?.join(", ")));
    };
    let fields: Option<Vec<_>> = def
        .non_enum_variant()
        .fields
        .iter()
        .zip(values)
        .filter(|(_, (_, ty))| !is_marker(*ty))
        .map(|(field, (value, ty))| {
            let value = format_const_value(tcx, renames, all_type_names, value, ty)?;
            let name = format_name(all_type_names, field.name.as_str());
            Some(format!("{}: {}", name, value))
        })
        .collect();
    let name = resolve_name(tcx.item_name(def.did()).as_str(), renames);
    Some(format!("{} {{ {} }}", name, fields?.join(", ")))
}

/// A field, parameter or variable, which must not have the name of a type.
fn format_name(all_type_names: &HashSet<String>, name: &str) -> String {
    if all_type_names.contains(name) {
        format!("{}_", name)
    } else if name.starts_with(|c: char| c.is_ascii_digit()) {
        // (Alumina has no tuple structs.)
        format!("_{}", name)
    } else {
        name.to_string()
    }
}

/// Format a scalar value based on its type.
fn format_scalar(
    scalar: rustc_middle::mir::interpret::Scalar,
    ty: rustc_middle::ty::Ty<'_>,
) -> Option<String> {
    use rustc_middle::ty::TyKind;
    let scalar_int = scalar.try_to_scalar_int().ok()?;
    match ty.kind() {
        TyKind::Int(int_ty) => {
            let val: i128 = match int_ty {
                rustc_middle::ty::IntTy::I8 => scalar_int.to_i8() as i128,
                rustc_middle::ty::IntTy::I16 => scalar_int.to_i16() as i128,
                rustc_middle::ty::IntTy::I32 => scalar_int.to_i32() as i128,
                rustc_middle::ty::IntTy::I64 => scalar_int.to_i64() as i128,
                rustc_middle::ty::IntTy::I128 => scalar_int.to_i128(),
                rustc_middle::ty::IntTy::Isize => scalar_int.to_int(scalar_int.size()),
            };
            Some(format!("{}", val))
        }
        TyKind::Uint(uint_ty) => {
            let val: u128 = match uint_ty {
                rustc_middle::ty::UintTy::U8 => scalar_int.to_u8() as u128,
                rustc_middle::ty::UintTy::U16 => scalar_int.to_u16() as u128,
                rustc_middle::ty::UintTy::U32 => scalar_int.to_u32() as u128,
                rustc_middle::ty::UintTy::U64 => scalar_int.to_u64() as u128,
                rustc_middle::ty::UintTy::U128 => scalar_int.to_u128(),
                rustc_middle::ty::UintTy::Usize => scalar_int.to_uint(scalar_int.size()),
            };
            Some(format!("{}", val))
        }
        TyKind::Float(float_ty) => match float_ty {
            rustc_middle::ty::FloatTy::F32 => {
                Some(format!("{}", f32::from_bits(scalar_int.to_u32())))
            }
            rustc_middle::ty::FloatTy::F64 => {
                Some(format!("{}", f64::from_bits(scalar_int.to_u64())))
            }
            _ => None,
        },
        TyKind::Bool => {
            let val = scalar_int.try_to_bool().ok()?;
            Some(format!("{}", val))
        }
        _ => None,
    }
}

fn collect_item(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    seen: &mut HashSet<DefId>,
    item: &rustc_hir::Item,
    out: &mut Vec<CollectedItem>,
) {
    use rustc_hir::ItemKind as HIRItemKind;

    if let HIRItemKind::Mod(_ident, module) = &item.kind {
        for &item_id in module.item_ids {
            let child = tcx.hir_item(item_id);
            collect_item(tcx, renames, all_type_names, seen, child, out);
        }
        return;
    }

    if let HIRItemKind::ForeignMod { abi: _, items } = &item.kind {
        for &foreign_item_id in *items {
            let foreign_item = tcx.hir_foreign_item(foreign_item_id);
            let def_id = foreign_item.owner_id.def_id.to_def_id();
            if seen.insert(def_id) {
                collect_foreign_item(tcx, renames, all_type_names, foreign_item, out);
            }
        }
        return;
    }

    if let HIRItemKind::Use(tree) = &item.kind {
        let mut aliases = Vec::new();
        reexported_aliases(tcx, tree, &mut aliases);
        for (name, ty_str) in aliases {
            // (They can be passed on several times.)
            if !out
                .iter()
                .any(|i| i.kind == ItemKind::TypeAlias && i.name == name)
            {
                out.push(CollectedItem {
                    text: format!("type {} = {};", name, ty_str),
                    name,
                    kind: ItemKind::TypeAlias,
                });
            }
        }
        return;
    }

    let def_id = item.owner_id.def_id.to_def_id();
    if !seen.insert(def_id) {
        return;
    }

    match &item.kind {
        HIRItemKind::TyAlias(ident, _generics, ty) => {
            let name = resolve_name(ident.as_str(), renames);
            let ty_str = format_ty(tcx, renames, ty);
            out.push(CollectedItem {
                name: name.clone(),
                kind: ItemKind::TypeAlias,
                text: format!("type {} = {};", name, ty_str),
            });
        }
        HIRItemKind::Struct(ident, _generics, variant_data) => {
            if ident.as_str() == "Padding" {
                return;
            }
            let name = resolve_name(ident.as_str(), renames);
            let fields = variant_data.fields();
            if !fields.is_empty() && fields.iter().all(|f| is_marker(field_ty(tcx, f))) {
                // (Opaque, as what the crate's `extern_ty!` makes.)
                out.push(CollectedItem {
                    name: name.clone(),
                    kind: ItemKind::Enum,
                    text: format!("enum {} {{}}", name),
                });
                return;
            }
            let attrs = format_repr_attrs(tcx, def_id);
            let body =
                format_struct_or_union(tcx, renames, all_type_names, "struct", &name, variant_data);
            out.push(CollectedItem {
                name: name.clone(),
                kind: ItemKind::Struct,
                text: format!("{}{}", attrs, body),
            });
        }
        HIRItemKind::Union(ident, _generics, variant_data) => {
            let name = resolve_name(ident.as_str(), renames);
            let attrs = format_repr_attrs(tcx, def_id);
            let body =
                format_struct_or_union(tcx, renames, all_type_names, "union", &name, variant_data);
            out.push(CollectedItem {
                name: name.clone(),
                kind: ItemKind::Union,
                text: format!("{}{}", attrs, body),
            });
        }
        HIRItemKind::Enum(ident, _generics, enum_def) => {
            if enum_def.variants.is_empty() {
                let name = resolve_name(ident.as_str(), renames);
                out.push(CollectedItem {
                    name: name.clone(),
                    kind: ItemKind::Enum,
                    text: format!("enum {} {{}}", name),
                });
            }
        }
        HIRItemKind::Const(ident, _generics, ty, rhs) => {
            let value = eval_const(tcx, renames, all_type_names, def_id).or_else(|| match rhs {
                rustc_hir::ConstItemRhs::Body(body_id) => {
                    let body = tcx.hir_body(*body_id);
                    try_format_expr(tcx, renames, all_type_names, body.value).ok()
                }
                _ => None,
            });
            collect_const(tcx, renames, ident, ty, value, out);
        }
        // (One that cannot change, such as WASI's `CLOCK_REALTIME`, is as good as a constant.)
        HIRItemKind::Static(hir::Mutability::Not, ident, ty, body_id) => {
            let body = tcx.hir_body(*body_id);
            let value = try_format_expr(tcx, renames, all_type_names, body.value).ok();
            collect_const(tcx, renames, ident, ty, value, out);
        }
        HIRItemKind::Fn {
            ident,
            sig,
            generics,
            body,
            ..
        } => {
            let has_const_params = generics
                .params
                .iter()
                .any(|p| matches!(p.kind, hir::GenericParamKind::Const { .. }));
            if has_const_params {
                return; // (Alumina has none, and these are only for the crate itself.)
            }
            let name = ident.as_str().to_string();
            let body = tcx.hir_body(*body);
            let decl = sig.decl;
            let generic_params: Vec<String> = generics
                .params
                .iter()
                .filter_map(|p| {
                    if let rustc_hir::GenericParamKind::Type { .. } = p.kind {
                        Some(p.name.ident().as_str().to_string())
                    } else {
                        None
                    }
                })
                .collect();
            let generics_str = if generic_params.is_empty() {
                String::new()
            } else {
                format!("<{}>", generic_params.join(", "))
            };
            let params: Vec<String> = decl
                .inputs
                .iter()
                .zip(body.params.iter())
                .map(|(ty, param)| {
                    let ty_str = format_ty(tcx, renames, ty);
                    let param_name = try_format_pat(param.pat).unwrap_or_else(|_| "_".to_string());
                    format!("{}: {}", format_name(all_type_names, &param_name), ty_str)
                })
                .collect();
            let ret = format_fn_ret(tcx, renames, &decl.output);
            let text = match try_format_fn_body(tcx, renames, all_type_names, body.value) {
                Ok(body_str) => {
                    format!(
                        "#[inline(always)]\nfn {}{}({}){} {{\n{}\n}}",
                        name,
                        generics_str,
                        params.join(", "),
                        ret,
                        body_str
                    )
                }
                Err(()) => {
                    format!("#[inline(always)]\nfn {}{}({}){} {{\n    compile_fail!(\"unsupported\")\n}}", name, generics_str, params.join(", "), ret)
                }
            };
            out.push(CollectedItem {
                name,
                kind: ItemKind::Fn,
                text,
            });
        }
        _ => {}
    }
}

fn collect_const(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    ident: &rustc_span::Ident,
    ty: &hir::Ty,
    value: Option<String>,
    out: &mut Vec<CollectedItem>,
) {
    let Some(value) = value else {
        eprintln!(
            "Note: left out the constant {}, which has no translation",
            ident
        );
        return;
    };
    out.push(CollectedItem {
        name: ident.as_str().to_string(),
        kind: ItemKind::Const,
        text: format!(
            "const {}: {} = {};",
            ident,
            format_ty(tcx, renames, ty),
            value
        ),
    });
}

fn format_repr_attrs(tcx: TyCtxt<'_>, def_id: DefId) -> String {
    let repr = tcx.adt_def(def_id).repr();
    let mut attrs = String::new();
    if let Some(pack) = repr.pack {
        attrs.push_str(&format!("#[packed({})]\n", pack.bytes()));
    }
    if let Some(align) = repr.align {
        attrs.push_str(&format!("#[align({})]\n", align.bytes()));
    }
    attrs
}

fn field_ty<'tcx>(tcx: TyCtxt<'tcx>, field: &hir::FieldDef<'_>) -> ty::Ty<'tcx> {
    tcx.type_of(field.def_id).skip_binder()
}

fn format_struct_or_union(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    keyword: &str,
    name: &str,
    variant_data: &rustc_hir::VariantData,
) -> String {
    let fields: Vec<_> = variant_data
        .fields()
        .iter()
        .filter(|f| !is_marker(field_ty(tcx, f)))
        .collect();
    if fields.is_empty() {
        return format!("{} {} {{}}", keyword, name);
    }

    let mut s = format!("{} {} {{\n", keyword, name);
    for field in &fields {
        let field_name = format_name(all_type_names, field.ident.as_str());
        let ty_str = format_ty(tcx, renames, field.ty);
        writeln!(s, "    {}: {},", field_name, ty_str).unwrap();
    }
    s.push('}');
    s
}

fn collect_foreign_item(
    tcx: TyCtxt<'_>,
    renames: &Renames,
    all_type_names: &HashSet<String>,
    item: &rustc_hir::ForeignItem,
    out: &mut Vec<CollectedItem>,
) {
    match &item.kind {
        rustc_hir::ForeignItemKind::Fn(sig, params, _generics) => {
            let name = item.ident.as_str().to_string();
            let decl = sig.decl;
            let params: Vec<String> = decl
                .inputs
                .iter()
                .zip(params.iter())
                .map(|(ty, param)| {
                    let ty_str = format_ty(tcx, renames, ty);
                    let name = try_format_pat(param.pat).unwrap_or_else(|_| "_".to_string());
                    format!("{}: {}", format_name(all_type_names, &name), ty_str)
                })
                .collect();
            let ret = format_fn_ret(tcx, renames, &decl.output);
            let params_str = if decl.c_variadic() {
                format!("{}, ...", params.join(", "))
            } else {
                params.join(", ")
            };
            out.push(CollectedItem {
                name: name.clone(),
                kind: ItemKind::ExternFn,
                text: format!("extern \"C\" fn {}({}){};", name, params_str, ret),
            });
        }
        rustc_hir::ForeignItemKind::Static(ty, _mutbl, _safety) => {
            let name = item.ident.as_str().to_string();
            let ty_str = format_ty(tcx, renames, ty);
            // (All statics of Alumina can be changed.)
            let text = format!("extern \"C\" static {}: {};", name, ty_str);
            out.push(CollectedItem {
                name,
                kind: ItemKind::ExternStatic,
                text,
            });
        }
        rustc_hir::ForeignItemKind::Type => {
            let name = resolve_name(item.ident.as_str(), renames);
            out.push(CollectedItem {
                name: name.clone(),
                kind: ItemKind::Enum,
                text: format!("enum {} {{}}", name),
            });
        }
    }
}

impl rustc_driver::Callbacks for ItemCollector {
    fn after_analysis(&mut self, _compiler: &Compiler, tcx: TyCtxt<'_>) -> Compilation {
        let target = &tcx.sess.target;
        self.target_info = Some(TargetInfo {
            arch: target.arch.to_string(),
            os: target.os.to_string(),
            env: target.env.to_string(),
        });

        // Pass 1: collect all names to detect conflicts
        let mut value_names = HashSet::new();
        let mut type_names = HashSet::new();
        let mut seen = HashSet::new();
        for id in tcx.hir_free_items() {
            let item = tcx.hir_item(id);
            collect_names(tcx, &mut seen, item, &mut value_names, &mut type_names);
        }
        let renames = build_renames(&value_names, &type_names);
        if !renames.is_empty() {
            eprintln!(
                "Note: renamed {} types to avoid name conflicts: {:?}",
                renames.len(),
                renames
            );
        }
        let all_type_names = build_all_type_names(&type_names, &renames);

        // Pass 2: collect items
        let mut seen = HashSet::new();
        for id in tcx.hir_free_items() {
            let item = tcx.hir_item(id);
            collect_item(
                tcx,
                &renames,
                &all_type_names,
                &mut seen,
                item,
                &mut self.items,
            );
        }

        Compilation::Stop
    }
}

/// Build a minimal cfg expression for a set of target indices.
/// Returns None if all targets are covered (no cfg needed).
fn simplify_cfg(target_indices: &[usize], all_targets: &[TargetInfo]) -> Option<String> {
    let n = all_targets.len();
    if target_indices.len() == n {
        return None; // all targets
    }

    let idx_set: HashSet<usize> = target_indices.iter().copied().collect();
    let complement: Vec<usize> = (0..n).filter(|i| !idx_set.contains(i)).collect();
    let sorted_indices: Vec<usize> = target_indices.to_vec();

    let props = ["target_arch", "target_os", "target_env"];

    // Try single property match
    for prop in &props {
        let values: HashSet<&str> = target_indices
            .iter()
            .map(|&i| all_targets[i].get_prop(prop))
            .collect();
        for val in &values {
            if val.is_empty() {
                continue;
            }
            let matching: Vec<usize> = (0..n)
                .filter(|&i| all_targets[i].get_prop(prop) == *val)
                .collect();
            if matching == sorted_indices {
                return Some(format!("{} = \"{}\"", prop, val));
            }
        }
    }

    // Try negated single property
    for prop in &props {
        let comp_values: HashSet<&str> = complement
            .iter()
            .map(|&i| all_targets[i].get_prop(prop))
            .collect();
        for val in &comp_values {
            if val.is_empty() {
                continue;
            }
            let excluded: Vec<usize> = (0..n)
                .filter(|&i| all_targets[i].get_prop(prop) == *val)
                .collect();
            if excluded == complement {
                return Some(format!("not({} = \"{}\")", prop, val));
            }
        }
    }

    // Try disjunction of same-property values (e.g., any(target_arch = "x", target_arch = "y"))
    for prop in &props {
        let values: HashSet<&str> = target_indices
            .iter()
            .map(|&i| all_targets[i].get_prop(prop))
            .collect();
        let matching: HashSet<usize> = (0..n)
            .filter(|&i| {
                let v = all_targets[i].get_prop(prop);
                !v.is_empty() && values.contains(v)
            })
            .collect();
        if matching == idx_set && values.len() > 1 {
            let mut vals: Vec<&str> = values.into_iter().collect();
            vals.sort();
            let parts: Vec<String> = vals
                .iter()
                .map(|v| format!("{} = \"{}\"", prop, v))
                .collect();
            return Some(format!("any({})", parts.join(", ")));
        }
    }

    // Try two-property conjunction (all(prop1 = "v1", prop2 = "v2"))
    for i in 0..props.len() {
        for j in (i + 1)..props.len() {
            let pairs: HashSet<(&str, &str)> = target_indices
                .iter()
                .map(|&idx| {
                    (
                        all_targets[idx].get_prop(props[i]),
                        all_targets[idx].get_prop(props[j]),
                    )
                })
                .collect();
            for &(v1, v2) in &pairs {
                if v1.is_empty() || v2.is_empty() {
                    continue;
                }
                let matching: Vec<usize> = (0..n)
                    .filter(|&idx| {
                        all_targets[idx].get_prop(props[i]) == v1
                            && all_targets[idx].get_prop(props[j]) == v2
                    })
                    .collect();
                if matching == sorted_indices {
                    return Some(format!(
                        "all({} = \"{}\", {} = \"{}\")",
                        props[i], v1, props[j], v2
                    ));
                }
            }
        }
    }

    // Fallback: enumerate with any(all(...), ...)
    let mut clauses: Vec<String> = Vec::new();
    for &idx in target_indices {
        let t = &all_targets[idx];
        let mut parts = Vec::new();
        parts.push(format!("target_arch = \"{}\"", t.arch));
        parts.push(format!("target_os = \"{}\"", t.os));
        if !t.env.is_empty() {
            parts.push(format!("target_env = \"{}\"", t.env));
        }
        if parts.len() == 1 {
            clauses.push(parts.into_iter().next().unwrap());
        } else {
            clauses.push(format!("all({})", parts.join(", ")));
        }
    }
    if clauses.len() == 1 {
        Some(clauses.into_iter().next().unwrap())
    } else {
        Some(format!("any({})", clauses.join(", ")))
    }
}

/// Variant text + which target indices have this exact text.
struct MergedVariant {
    text: String,
    target_indices: Vec<usize>,
}

/// Merge items from all targets into a single output.
fn merge_items(per_target_items: &[Vec<CollectedItem>], all_targets: &[TargetInfo]) -> String {
    // Build map: (kind, name) -> list of (text, target_indices)
    let mut map: BTreeMap<(ItemKind, String), Vec<MergedVariant>> = BTreeMap::new();

    for (target_idx, items) in per_target_items.iter().enumerate() {
        for item in items {
            let key = (item.kind, item.name.clone());
            let variants = map.entry(key).or_default();
            // Check if we already have this exact text
            if let Some(v) = variants.iter_mut().find(|v| v.text == item.text) {
                v.target_indices.push(target_idx);
            } else {
                variants.push(MergedVariant {
                    text: item.text.clone(),
                    target_indices: vec![target_idx],
                });
            }
        }
    }

    // Group by kind for output
    let mut output = String::new();
    writeln!(output, "#![allow(unused_parameter)]").unwrap();
    writeln!(output, "//! Platform-specific libc bindings.").unwrap();
    writeln!(output).unwrap();
    writeln!(output, "// Auto-generated. Do not edit.").unwrap();
    writeln!(output, "use libc::prelude::*;").unwrap();

    let kind_order = [
        ItemKind::TypeAlias,
        ItemKind::Enum,
        ItemKind::Struct,
        ItemKind::Union,
        ItemKind::Const,
        ItemKind::ExternFn,
        ItemKind::ExternStatic,
        ItemKind::Fn,
    ];

    // Collect (cfg, text) pairs in output order, with None entries as section breaks
    // We use a special sentinel to represent section breaks between kind groups.
    enum OutputItem {
        SectionBreak,
        Item { cfg: Option<String>, text: String },
    }

    let mut items: Vec<OutputItem> = Vec::new();

    for kind in &kind_order {
        let entries: Vec<_> = map.iter().filter(|((k, _), _)| k == kind).collect();

        if entries.is_empty() {
            continue;
        }

        items.push(OutputItem::SectionBreak);

        for ((_, _name), variants) in entries {
            for variant in variants {
                let cfg = simplify_cfg(&variant.target_indices, all_targets);
                items.push(OutputItem::Item {
                    cfg,
                    text: variant.text.clone(),
                });
            }
        }
    }

    // Emit items, grouping consecutive items with the same cfg into blocks
    let mut i = 0;
    while i < items.len() {
        match &items[i] {
            OutputItem::SectionBreak => {
                writeln!(output).unwrap();
                i += 1;
            }
            OutputItem::Item {
                cfg: None,
                ref text,
            } => {
                writeln!(output, "{}", text).unwrap();
                i += 1;
            }
            OutputItem::Item {
                cfg: Some(cfg_str),
                ref text,
            } => {
                // Find the run of consecutive Item entries with the same cfg
                let mut j = i + 1;
                while j < items.len() {
                    match &items[j] {
                        OutputItem::Item { cfg: Some(c), .. } if c == cfg_str => j += 1,
                        _ => break,
                    }
                }
                let count = j - i;
                if count == 1 {
                    writeln!(output, "#[cfg({})]", cfg_str).unwrap();
                    writeln!(output, "{}", text).unwrap();
                } else {
                    writeln!(output, "#[cfg({})]", cfg_str).unwrap();
                    writeln!(output, "{{").unwrap();
                    for item in &items[i..j] {
                        if let OutputItem::Item { text: ref t, .. } = item {
                            for line in t.lines() {
                                writeln!(output, "    {}", line).unwrap();
                            }
                        }
                    }
                    writeln!(output, "}}").unwrap();
                }
                i = j;
            }
        }
    }

    output
}

/// Generate Alumina libc bindings (.alu) from the Rust libc crate.
#[derive(Parser)]
struct Args {
    /// Path to the libc crate's lib.rs
    lib_path: String,

    /// Output directory for generated .alu files
    #[arg(short, long)]
    output: PathBuf,

    /// Target triples to generate bindings for
    #[arg(short, long, required = true)]
    target: Vec<String>,
}

fn main() {
    let args = Args::parse();

    fs::create_dir_all(&args.output).unwrap_or_else(|e| {
        eprintln!(
            "Cannot create output directory {}: {}",
            args.output.display(),
            e
        );
        std::process::exit(1);
    });

    let mut all_targets: Vec<TargetInfo> = Vec::new();
    let mut per_target_items: Vec<Vec<CollectedItem>> = Vec::new();

    for target in &args.target {
        eprintln!("Collecting items for {} ...", target);

        let compiler_args: Vec<String> = vec![
            "libc-dumper".to_string(),
            args.lib_path.clone(),
            "--edition=2021".to_string(),
            "--target".to_string(),
            target.clone(),
            // Nothing is compiled, and LLVM's options are for the whole process: those for
            // WebAssembly contradict those for a target before it.
            "-Zcodegen-backend=dummy".to_string(),
        ];

        let mut collector = ItemCollector {
            items: Vec::new(),
            target_info: None,
        };

        compiler_entrypoint(&compiler_args, &mut collector);

        all_targets.push(collector.target_info.expect("target info not set"));
        per_target_items.push(collector.items);
    }

    eprintln!("Merging items across {} targets ...", all_targets.len());
    let merged = merge_items(&per_target_items, &all_targets);

    let output_path = args.output.join("bindings.alu");
    eprintln!("Writing {} ...", output_path.display());
    fs::write(&output_path, &merged).unwrap_or_else(|e| {
        panic!("Cannot write {}: {}", output_path.display(), e);
    });

    eprintln!(
        "Done. Generated merged bindings in {}",
        output_path.display()
    );
}
