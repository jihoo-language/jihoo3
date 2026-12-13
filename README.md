# jihoo3

jihoo3 pairs a self-hosted Jihoo compiler with a small type theory kernel.
Each new judgment comes with a machine-checked proof about the Jihoo
implementation.

The [checker](kernel/typing.jh) handles Boolean literals and variables.
`typing.check_in(ctx, term, ty)` checks a term against a list of assumptions.
In `[Empty, Bool]`, `Var(0)` has type `Empty` and `Var(1)` has type `Bool`.
Both literals always have type `Bool`. Negative and out-of-range indices
are rejected.

`typing.check(term, ty)` uses the empty context, where no term has type
`Empty`. When you prepend an assumption, `typing.weaken(term)` shifts
each variable one position to the right and leaves literals unchanged.
For example, `Var(0)` in `[Empty]` becomes `Var(1)` in `[Bool, Empty]`.
The function returns `None` for negative indices and the largest `i64`.

To remove the first assumption, `typing.substitute(term, replacement)`
replaces `Var(0)`, shifts higher indices down one and keeps literals.
For example, using `True` to discharge `Bool` in `[Bool, Empty]` turns
`Var(0)` into `True` and `Var(1)` into `Var(0)` in `[Empty]`.

The [Lean proof](proofs/Typing.lean) covers all four functions at the
source level. Weakening preserves typing when the extended context fits
in `i64`. Substitution preserves typing when the replacement checks at
the removed type in the smaller context. Call `check_in` to check that
premise. Binders and dependent types are future work.

[Roadmap](ROADMAP.md) · [Formal verification-driven development](FVDD.md) ·
[Compiler documentation](docs/README.md) · [Contributor guide](AGENTS.md)

## Verify the kernel

On Linux with the [host build tools](#run-a-program), Python 3 and
[Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0), run
the following command from the repository root.

```sh
./verify
```

It prepares the compiler, checks which source the [caller](tests/kernel.jh)
loads, runs the proof and executes the native cases. See the [FVDD guide](FVDD.md)
for setup, the exact theorem and the limits of the proof.

## Run a program

The compiler builds offline without Lean. On x86_64 or aarch64 Linux with
glibc, start in the repository root.

```sh
./dev
out/dev-jihoo run examples/hello.jh
```

The example prints `Hello, jihoo!`. The launcher verifies the
[bundled seed](bootstrap/README.md) and builds `out/dev-jihoo` from
[the compiler sources](compiler/main.jh). It needs Bash, GNU coreutils,
awk, tar, gzip, flock and taskset. The native backend and linker are built in.

To try a successful program and an expected borrow error, run the two
[focused cases](docs/internals/testing.md#focused-local-feedback) together.

```sh
./dev test tests/run/basics.jh tests/fail/borrow_mut_twice.jh
```

## Host compiler

The compiler, libraries, examples and tests started from jihoo2 commit
`849a9b0ac3ffb4c29a99784855ad4ac58cbbf87e`, before its Cubical checker.
This tree omits the quantum and GPU libraries, certified slice operations
and closed arena worlds. For ordinary programs, use
[slice iteration](docs/language/effects.md#avoiding-panic-checks),
checked indexing and [typed arenas](docs/language/data-oriented.md).
The [compiler workflow](docs/internals/testing.md#continuous-integration)
checks the host build and selected programs.

The executable keeps the name `jihoo`. `out/dev-jihoo --version` prints
`jihoo 0.1.0-dev`. The [bootstrap archives](bootstrap/) still contain
Jihoo `0.6.0` with their original checksums.

The source is distributed under [Apache-2.0](LICENSE).
