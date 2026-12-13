# Formal verification-driven development

In jihoo3, a kernel rule and the proof that justifies it are one change.
Start with the smallest useful judgment and recheck the consequences of
each edit before adding another rule.

## Run the check

Use the [Linux compiler environment](README.md#run-a-program), Python 3
and [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0).
With elan on `PATH`, `elan toolchain install "$(cat proofs/lean-toolchain)"`
installs the pinned version. A direct installation also works if `lean -V`
prints `4.36.0`. There are no external Lean packages. Once Lean is
installed, verification works offline.

```sh
./verify
```

The [driver](verify) builds or reuses the development compiler, checks
its inputs, typechecks the caller, runs Lean and executes the native
assertions. Failure at any step returns a nonzero exit status. Use
`./verify --proof-only` to skip native execution while still checking the
source and proof.

## What the theorem says

A context Γ lists the types of the available variables, starting at
position zero. In [Typing.lean](proofs/Typing.lean), `Derives` gives
each Boolean literal type `Bool` in any context. The variable rule uses
a separate relation `Lookup`. Its first rule selects the head of a list.
Its second rule skips one assumption and increments the position. Neither
rule calls the checker or tests a length.

```text
For every context Γ, term t and type A,
    check_in(Γ, t, A) = true  ↔  Derives(Γ, t, A).
    check(t, A)       = true  ↔  Derives([], t, A).
```

`Kernel.sound` proves that every acceptance has a derivation.
`Kernel.complete` proves that the checker accepts every derivable judgment.
`Kernel.variable_iff` relates acceptance of `Var(i)` to a valid index with
the requested type in that slot. Negative and out-of-range indices yield
`false`. `Kernel.total` rules out a missing result, including a failed read.

`Kernel.closed_iff` recovers the original judgment. `Kernel.no_empty`
excludes every derivation at `Empty` in the empty context, and
`Kernel.reject_empty` transfers that result to the checker.
`Kernel.assume_empty` proves that `Var(0)` has type `Empty` in `[Empty]`.
The [roadmap](ROADMAP.md) gives examples of both entry points.

## Which code did we verify?

1. The [native caller](tests/kernel.jh) imports [`kernel.typing`](kernel/typing.jh)
   directly. The driver checks the compiler's dependency manifest. The
   import must resolve to that exact file and the checker has no explicit
   imports. Additional Jihoo files under `kernel/` fail verification until
   coverage is extended.
2. Lean's `include_str` reads the Jihoo file on every run. An elaborator
   proposes a `Program` with ordered literal arms and a sequence of tests
   for the variable arm. It reads both the literal answers and the order
   of the tests from the file, independently of `Derives`.
3. `Kernel.exact_source` proves by reflexivity that rendering the program
   reproduces the entire source string. The renderer includes the enum
   declarations, derived equality, signatures, match and empty-context
   wrapper. A quick comparison reports unsupported edits before the kernel
   checks the equality. The renderer builds a character list so this proof
   avoids repeated byte-array concatenation.
4. `Kernel.run` takes the first matching literal arm. The variable pattern
   is disjoint from the literal patterns. `Kernel.evalGuards` interprets
   `&&` from left to right. After a false test it skips the remaining
   tests. Reading a missing slot produces `none`, distinct from a normal
   rejection `some false`. `Kernel.total` lets `Kernel.checkIn` extract
   the Boolean without a fallback.
5. `Kernel.verified` combines the source equality, evaluation result and
   equivalence with `Derives` for the public entry points. Native cases
   exercise the compiled code on representative inputs, including the
   smallest and largest `i64` indices.

The supported syntax is deliberately small. Literal arms can change order
and result. The variable arm accepts conjunctions of `i >= 0`, `i < ctx.len`
and `ctx[i] == ty`. Even a comment or a spacing change outside the renderer
fails the source equality. Extend the syntax and its interpretation together
when a new rule needs more expressive code.

## Trusted assumptions

The proof relies on Lean's kernel and the source text supplied by
`include_str`. The source interpretation assumes Jihoo's constructor
matching, Boolean operations, derived equality on `Ty`, signed comparisons,
zero-based indexing and [short-circuit evaluation](docs/language/syntax.md)
have the meanings used in the model. A valid slice is modeled by a list
in the same order, with a nonnegative length representable as `i64`.
Lean uses mathematical integers for indices. The checker only compares
and indexes them, with no fixed-width arithmetic to model.

The driver relies on the file system and the compiler's report of module
resolution. Compilation, runtime behavior and hardware remain trusted for
native execution. The theorem covers the source fragment. Correctness of
code generation and results about larger type theories remain open.

The Lean file audits transitive axiom dependencies, including those of
helper lemmas. Every audited result has an empty axiom list. An incomplete
proof, any axiom dependency or a missing final audit fails verification.

## How to test the proofs

In a disposable checkout, change one decision in `kernel/typing.jh` and
keep the proof and specification fixed. Run the native and proof checks
separately.

```sh
./dev --fast
out/dev-jihoo run --no-cache -I . tests/kernel.jh
./verify --proof-only
```

| Edit | Native failure | Failed proof |
| --- | --- | --- |
| Accept `True` at `Empty` | Invalid literal accepted | `Kernel.sound` |
| Reject `False` at `Bool` | Valid literal rejected | `Kernel.complete` |
| Delete ` && ctx[i] == ty` | `Var(0)` accepted at `Bool` in `[Empty, Bool]` | `Kernel.sound` |
| Delete ` && i < ctx.len` | Index out of bounds | `Kernel.total` |

For each edit `Kernel.exact_source` must still pass. A compilation failure
or a failed example alone leaves the experiment incomplete. Restore the
source before the next edit and run `./verify` again at the end. The
[kernel workflow](.github/workflows/kernel.yml) checks all four failures
on pull requests and pushes to `main`.

## Feedback time

On x86_64 Linux with Python 3.15.2, Lean 4.36.0 and Jihoo 0.1.0-dev, one
clean checkout took **6.20 s** including the compiler build. Lean was
already installed. With the compiler ready, five edits took a median
of **0.80 s** from saving the file through `./verify`, including native
execution. Each edit swapped the two bounds tests before `ctx[i] == ty`,
changing the source while preserving the decisions. These are observations
on one machine.

## Extending the kernel

1. State one judgment, its assumptions and one acceptance and rejection.
   Check whether existing rules suffice and list earlier results at risk.
2. Implement one decision in the public entry point. Cover each success
   path and every dependency it uses. Keep the typing rules independent.
3. Prove the changed claim and recheck earlier results. A resource limit
   or a new failure outcome needs an explicit place in the statement.
4. Introduce a deliberate error and confirm the proof catches it. Restore
   the implementation and rerun the check.
5. Record the theorems, assumptions and feedback time after an actual
   source edit in the [roadmap](ROADMAP.md) or here.

If verification becomes expensive or a proof stalls, shrink the rule or
improve the lemmas. Keep the last verified fragment usable throughout.
