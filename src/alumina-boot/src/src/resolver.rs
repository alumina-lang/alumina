use crate::ast::Ty;
use crate::common::{CodeDiagnostic, CycleGuardian};
use crate::src::path::{Path, PathSegment};
use crate::src::scope::{NamedItem, NamedItemKind, Scope, ScopeInner};

pub struct NameResolver<'ast, 'src> {
    cycle_guardian: CycleGuardian<(u32, *const ScopeInner<'ast, 'src>, Path<'ast>)>,
}

#[derive(Debug)]
pub enum ScopeResolution<'ast, 'src> {
    Scope(Scope<'ast, 'src>),
    // Defered scope resolution is used where we cannot determine the item type during
    // the first pass, e.g. when resolving a T is:associated_fn where T is not monomorphized yet,
    // but also to be able to resolve mixin methods, enum members and other type-associated
    // items (type is TBD).
    Defered(Ty<'ast>),
}

#[derive(Debug)]
pub enum ItemResolution<'ast, 'src> {
    Item(NamedItem<'ast, 'src>),
    Defered(Ty<'ast>, PathSegment<'ast>),
}

// Name resolution has the following order:
// - explicitely named items and imports in each scope (including aliases, i.e. use foo::bar::X as Y;)
// - star imports (use foo::bar::*;)
// - items in parent scope
// As star imports are weaker than explicit imports, that allows local definitions to shadow them.
impl<'ast, 'src> NameResolver<'ast, 'src> {
    pub fn new() -> Self {
        NameResolver {
            cycle_guardian: CycleGuardian::new(),
        }
    }

    pub fn resolve_scope(
        &mut self,
        self_scope: Scope<'ast, 'src>,
        path: Path<'ast>,
    ) -> Result<ScopeResolution<'ast, 'src>, CodeDiagnostic> {
        self.resolve_scope_impl(self_scope, path, true)
    }

    /// The scopes that the star imports of a scope lead to, each of them once, in the order
    /// in which they are looked at: imported scopes can have star imports of their own, also
    /// of each other. With `ancestors`, the ones around them are included.
    fn star_imported(
        &mut self,
        scope: &Scope<'ast, 'src>,
        ancestors: bool,
    ) -> Vec<Scope<'ast, 'src>> {
        let mut found = Vec::new();
        self.collect_star_imported(scope, ancestors, &mut found);
        found
    }

    fn collect_star_imported(
        &mut self,
        scope: &Scope<'ast, 'src>,
        ancestors: bool,
        found: &mut Vec<Scope<'ast, 'src>>,
    ) {
        let imports: Vec<_> = scope.inner().star_imports().cloned().collect();
        for import in imports {
            // Mostly, the module can be found without other star imports.
            let resolution = self
                .resolve_scope_impl(scope.clone(), import.clone(), false)
                .or_else(|_| self.resolve_scope_impl(scope.clone(), import, true));

            let mut next = match resolution {
                Ok(ScopeResolution::Scope(imported)) => Some(imported),
                _ => None,
            };
            while let Some(imported) = next {
                if found.contains(&imported) {
                    break;
                }
                found.push(imported.clone());
                self.collect_star_imported(&imported, ancestors, found);
                next = imported.parent().filter(|_| ancestors);
            }
        }
    }

    fn resolve_scope_impl(
        &mut self,
        self_scope: Scope<'ast, 'src>,
        path: Path<'ast>,
        star_imports: bool,
    ) -> Result<ScopeResolution<'ast, 'src>, CodeDiagnostic> {
        let _guard = self
            .cycle_guardian
            .guard((star_imports as u32, self_scope.0.as_ptr(), path.clone()))
            .map_err(|_| CodeDiagnostic::CycleDetected)?;

        if path.absolute {
            return self.resolve_scope_impl(
                self_scope.find_root(),
                Path {
                    absolute: false,
                    segments: path.segments.clone(),
                },
                star_imports,
            );
        }

        if path.segments.is_empty() {
            return Ok(ScopeResolution::Scope(self_scope));
        }

        if let Some(result) = self.resolve_scope_in(&self_scope, &path) {
            return result;
        }

        if star_imports {
            for scope in self.star_imported(&self_scope, true) {
                if let Some(Ok(resolution)) = self.resolve_scope_in(&scope, &path) {
                    return Ok(resolution);
                }
            }
        }

        if let Some(parent) = self_scope.parent() {
            return self.resolve_scope_impl(parent, path, star_imports);
        }

        Err(CodeDiagnostic::UnresolvedPath(path.to_string()))
    }

    /// Resolves a path that starts with an item of the scope itself, if there is one.
    fn resolve_scope_in(
        &mut self,
        self_scope: &Scope<'ast, 'src>,
        path: &Path<'ast>,
    ) -> Option<Result<ScopeResolution<'ast, 'src>, CodeDiagnostic>> {
        let remainder = Path {
            absolute: false,
            segments: path.segments[1..].to_vec(),
        };

        let mut result = None;
        for item in self_scope.inner().items_with_name(path.segments[0].0) {
            match &item.kind {
                NamedItemKind::Placeholder(sym) if path.segments.len() == 1 => {
                    result = Some(Ok(ScopeResolution::Defered(Ty::Placeholder(*sym))));
                    break;
                }
                NamedItemKind::Type(item) if path.segments.len() == 1 => {
                    result = Some(Ok(ScopeResolution::Defered(Ty::Item(item))));
                    break;
                }
                NamedItemKind::TypeDef(item) if path.segments.len() == 1 => {
                    result = Some(Ok(ScopeResolution::Defered(Ty::Item(item))));
                    break;
                }
                NamedItemKind::Protocol(_) | NamedItemKind::Module => {
                    result =
                        Some(self.resolve_scope(item.scope.as_ref().unwrap().clone(), remainder));
                    break;
                }
                NamedItemKind::Alias(target) => {
                    result =
                        Some(self.resolve_scope(self_scope.clone(), target.join_with(remainder)));
                    break;
                }
                _ => {}
            }
        }

        if result.is_some() {
            self_scope.mark_used(path.segments[0].0);
        }
        result
    }

    pub fn resolve_item(
        &mut self,
        scope: Scope<'ast, 'src>,
        path: Path<'ast>,
    ) -> Result<ItemResolution<'ast, 'src>, CodeDiagnostic> {
        self.resolve_item_impl(scope.clone(), scope, path)
    }

    fn resolve_item_impl(
        &mut self,
        self_scope: Scope<'ast, 'src>,
        scope: Scope<'ast, 'src>,
        path: Path<'ast>,
    ) -> Result<ItemResolution<'ast, 'src>, CodeDiagnostic> {
        let _guard = self
            .cycle_guardian
            .guard((1, scope.0.as_ptr(), path.clone()))
            .map_err(|_| CodeDiagnostic::CycleDetected)?;

        if path.segments.is_empty() {
            return Err(CodeDiagnostic::UnresolvedPath(path.to_string()));
        }

        let last_segment = path.segments.last().unwrap();

        let containing_scope = match self.resolve_scope(scope.clone(), path.pop())? {
            ScopeResolution::Scope(scope) => scope,
            ScopeResolution::Defered(symbol) => {
                return Ok(ItemResolution::Defered(symbol, last_segment.clone()))
            }
        };

        if let Some(result) = self.resolve_item_in(&self_scope, &containing_scope, last_segment) {
            return result;
        }

        for imported in self.star_imported(&containing_scope, false) {
            if let Some(Ok(item)) = self.resolve_item_in(&self_scope, &imported, last_segment) {
                return Ok(item);
            }
        }

        if containing_scope == scope {
            if let Some(parent) = scope.parent() {
                return self.resolve_item_impl(self_scope, parent, path);
            }
        }

        Err(CodeDiagnostic::UnresolvedPath(path.to_string()))
    }

    /// Resolves the name of an item of the scope itself, if there is one.
    fn resolve_item_in(
        &mut self,
        self_scope: &Scope<'ast, 'src>,
        containing_scope: &Scope<'ast, 'src>,
        name: &PathSegment<'ast>,
    ) -> Option<Result<ItemResolution<'ast, 'src>, CodeDiagnostic>> {
        let mut result = None;
        for item in containing_scope.inner().items_with_name(name.0) {
            match &item.kind {
                NamedItemKind::Impl => continue,
                NamedItemKind::Alias(target) => {
                    result = Some(self.resolve_item_impl(
                        self_scope.clone(),
                        containing_scope.clone(),
                        target.clone(),
                    ));
                    break;
                }
                NamedItemKind::Macro(_)
                | NamedItemKind::Local(_)
                | NamedItemKind::Parameter(_)
                | NamedItemKind::BoundValue(_, _, _) => {
                    let original_func = self_scope.find_containing_function();
                    let current_func = containing_scope.find_containing_function();

                    if current_func.is_some() && original_func != current_func {
                        return Some(Err(CodeDiagnostic::CannotReferenceLocal(
                            name.0.to_string(),
                        )));
                    }
                    result = Some(Ok(ItemResolution::Item(item.clone())));
                    break;
                }
                _ => {
                    result = Some(Ok(ItemResolution::Item(item.clone())));
                    break;
                }
            }
        }

        if result.is_some() {
            containing_scope.mark_used(name.0);
        }
        result
    }
}
