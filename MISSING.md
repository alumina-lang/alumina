# List of known bugs and missing features

Issues that affect only one of the compilers are listed under "aluminac" and "alumina-boot". The other sections cover the language, the standard library, and the tools.

## aluminac

- No separate or incremental compilation. Every program is compiled from source, including the parts of the standard library that it uses
- Recursive protocol bounds (`protocol P<T: P<T>>`) are not supported
- Some errors cause spurious follow-up errors, e.g. "expression is not callable" for a variable whose type could not be determined
- Statics in a generic function are shared by all of its instances (also in `alumina-boot`)
- On macOS, a `const` or a `#[thread_local]` static of a packed struct with a pointer at an odd offset causes a linker error. Other statics are not affected
- A pointer to a local variable in the initializer of a static is dangling: `static P: &i32 = { let v = 7; &v };`. Pointers to literals and other rvalues are valid
- The initializer of a `#[thread_local]` static cannot call a function that stores a pointer to a literal other than a string, e.g. `W::new(&[1, 2, 3])`. Other statics are not affected
- If the definition of `A` contains the size of `B`, and `B` contains a pointer to `A` (`struct A { n: [u8; size_of::<B>()] }`, `struct B { a: &A }`), the result depends on which type is used first. If it is `B`, the error is "the definition of `B` depends on its own size"
- Generic arguments of a type are ignored if its associated function is used as a value. With `type I = G<i32>;`, `I::n()` is valid, but `let f = I::n;` and `let f = G::<i32>::n;` report "type hint required". As a workaround, use `G::n::<i32>`
- If a macro uses an argument twice and both uses cause a type error, only the first error is reported

For more details and the history, see the [development log](./docs/internals/development_log.md).

## Language

- "any/don't care" in protocol bounds. Especially for things like `Hashable` and `Formattable`, it would be great if users didn't need to introduce a new generic parameter for the hasher and formatter (since that complicates type inference).
  - Alternatively, allow pre-monomorphized types to be used as protocol bounds
  - This could be solved by `infer`. It needs to do the same thing as `check_protocol_bounds` - go through all the AST methods of the protocol in the bound and IR method of the type in the slot and
  match the slots on all of them. It's quite a lot of work and also `infer` will probably need to start looping until no more changes are made (e.g. in nested protocol bounds), but it would be quite awesome. By doing that, protocols would actually start *helping* type inference instead of making it harder.
- Some limited pattern matching in macros (optional arguments)
- Macros cannot define local items, and with `alumina-boot`, they cannot use anonymous functions either. This is quite bad and should be fixed.
- `if opt.is_some { opt.inner }` and  `if res.is_ok() { res.unwrap() }` do not spark joy. Full pattern matching is overkill, but this is very common and
  deserves a better idiom.
- a coherent story for operator overloading
- `use` of all members of an enum (`use E::*;`)
- Strings over several lines
- Indexing with a range that is in a variable: `let r = 0..2; a[r]`
- `dyn` pointers for certain builtin protocols. Specifically `dyn Callable<...>` would be very useful for being type-erased closures.
- get rid of println! and eprintln! in const-eval, give them separate names

## Grammar, parsing, AST

- Switch is a bit cumbersome at the moment / improve?
- macros could be more expressive (esp. accept type parameters) - but this needs a nice-looking syntax.

## Std library

- extras, nice to have:
  - date/time???? this is a big can of worms
    - durations/monotonic timer are implemented
  - removing directories that are not empty
  - `d[i]` for `Deque`, and `<` for arrays (slices have it: `a[..] < b[..]`)
  - JSON is in [libraries](./libraries/json). Some sort of Serde-like generic serialization/deserialization would be nice to have built-in
  - vectored I/O?

## Diagnostics

- More warnings and notes
  - Allocating collections and not freeing them - this would be pretty great to have if I can figure out a way to do it without false positives and in a generic enough fashion
    - OTOH, this is a bit of a slippery slope. Do I need to invent whole ownership system for this? If so, it's not happening, Alumina is not C++ or Rust even though it doesn't try very hard to not look like them.
- Add more specific spans to compile errors. It's pretty good right now, but could be better.

## alumina-boot

- Make IR inlining better
  - Better error messages for why recursive functions can't be inlined (rather than just "Unpopulated symbol")
- stack overflow in codegen stage because infinite size recursive structs are not rejected during monomorphization
    - could be a similar issue with protocols, though these are more coservative vis-a-vis recursion
- if tentative monomorphization fails (e.g. error), but type inference still succeeds, we are left with unpopulated symbols
    - this is now especially an issue with `when` expressions which do tentative mono during proto bound checking
    - This is a big problem, unfortunately there is no easy solution with the current `mono` architecture.
- Local items (functions, structs defined in linear scopes) that bind ambient generic parameters
  - Right now there is not even a good error message to say that this is not supported, just a cryptic "unbound placeholder" during mono
- "local with unknown type": it can happen that compilation fails with 0 errors and 0 warnings
- Get rid of all the redundant variable assignments and copying. I assume C compiler can optimize those well, but the
  generated code looks very bloated.
    - IR inlining and struct expressions made this much better
- Maybe run `elide_zst` on everything, not just when ZSTs are present
  - It works, but simple programs start being like 100,000 lines of generated C code. Not feasible until redundant variables are assigned
- Clean up `mono`. It's a mess.
  - It's been slightly cleaned up, and a major rewrite will probably never happen, now that there is `aluminac`.
- Should monomorphization and type checking be separate stages? Can this even be done with the loose duck-typed language?
- Will the compiler architecture scale to large programs?
    - So far it's looking good. Stdlib is ~70k lines of code and it compiles with tests in half a second. With serialized AST it's even faster and the bottleneck is mono, which means that even as stlib grows, small programs will still be fast to compile.
- AST expression should have a convenience builder, like the one for IR expressions. `expressions.rs` is overly verbose right now, especially with all the span tagging.
- Most panics should probably use `ice!` macro to report the source span where the compiler panicked
- Cross-compilation
  - Should be easy enough, as generated C code has almost no platform dependencies. This is more of a concern for the standard library to ensure `cfg` attributes are sprinkled around appropriately.
    - const eval needs to adjust usizes etc. to the target platform

## Exploratory

- tagged unions
  - I miss them quite a lot from Rust. They are not hard, but need a good syntax for `match`
- ability to monkey-patch in a nice way without linker tricks
- full Hindley-Milner type inference. Global type inference will pretty much require a full rewrite of `mono`, so whis would be a massive project, but it would also be super awesome to have
  - Type inference gaps are a big pain point right now, especially since there are so many places where adding a type hint is not even possible (e.g. when chaining methods).
- some sort of type-checking of pre-monomorphized functions might be useful. they can have pretty blatant errors inside that would fail to compile no matter what the type parameters are, but you don't know until you actually try to use it.
- attributes in reflection

## Tooling

- a compiler driver (i.e. Cargo)
- integrated codegen (a la `go generate` or procedural macros)
- a REPL. Totally doable with const-eval.

## Bikeshedding

- Name conventions (PascalCase, snake_case, ...)
  - This is settled now. See: Rust.
- Why "Alumina"?
  - Rust begets more Rust until everything is oxidized. Aluminium forms just a thin passivation layer leaving "bare metal" just under the surface (I am really stretching the metaphor here, the real reason is just that it is another metal oxide)
