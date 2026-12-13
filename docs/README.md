# jihoo3 documentation

## Project

- [Build the compiler and run a program](../README.md)
- [Roadmap and first proposed judgment](../ROADMAP.md)
- [Formal verification-driven development (FVDD)](../FVDD.md)
- [Contributor guide](../AGENTS.md)
- [Claude entry point](../CLAUDE.md)

## Compiler development

- [Bootstrap seed](../bootstrap/README.md)
- [Testing](internals/testing.md)
- [Self-hosting](internals/self-hosting.md)
- [Compiler architecture](internals/architecture.md)
- [Command line](reference/command-line.md)
- [Grammar](reference/grammar.md)
- [Builtins](reference/builtins.md)
- [Standard library](reference/standard-library.md)

## The Jihoo host language

The following pages document the compiler and libraries inherited from
jihoo2. Examples use `jihoo` as the executable name. After `./dev`,
use `out/dev-jihoo` from the repository root.

### Getting started

- [A tour](language/tour.md)
- [Syntax](language/syntax.md)
- [Coming from Rust](language/from-rust.md)
- [Types](language/types.md)
- [Modules](language/modules.md)
- [Structs, enums and patterns](language/data.md)
- [Errors](language/errors.md)

### Ownership and memory

- [Values and ownership](language/ownership.md)
- [Borrowing](language/borrowing.md)
- [Data by index](language/data-oriented.md)
- [Certified slice extents](language/extents.md)
- [Closed monotone arena worlds](language/worlds.md)
- [Threads](language/threads.md)

### Functions and types

- [Generics and traits](language/generics.md)
- [Compile-time evaluation](language/comptime.md)
- [Effect attributes](language/effects.md)
- [Reflection and derive](language/reflection.md)
- [Closures](language/closures.md)
- [Dynamic dispatch](language/dyn.md)
- [Iterator pipelines](language/iterators.md)
- [Closed type families](language/type-families.md)
- [Observer-indexed history types](language/observed-histories.md)
- [Graph divisor types](language/divisor-classes.md)

### Native and WebAssembly targets

- [Unsafe code and C](language/unsafe.md)
- [Profiles and targets](language/profiles.md)
- [WebAssembly](language/webassembly.md)

### Specialized compiler and library features

- [Reversible functions](language/reversible.md)
- [Exact erasure budgets](language/erasure.md)
- [Pebbling and checkpointing](language/pebbling.md)
- [Reverse-mode automatic differentiation](language/adjoint.md)
- [Quantum circuits](language/quantum.md)
- [Clifford circuits and stabilizers](language/stabilizer.md)
- [Phase polynomials and T-count optimization](language/tcount.md)
- [Exact single-qubit synthesis and Z rotations](language/gridsynth.md)
- [ZX-calculus rewriting and circuit extraction](language/zx.md)
- [Error correction and the ASL bridge](language/qec.md)
