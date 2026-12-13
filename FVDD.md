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
its inputs, typechecks the caller, runs Lean and compares the native
program's four decisions with the expected results. Failure at any step
returns a nonzero exit status. Use `./verify --proof-only` to skip native
execution while still checking the source and proof.

## What the first theorem says

The [first judgment](ROADMAP.md#first-milestone--one-judgment) asks whether
a closed Boolean literal has a specified type. In [Typing.lean](proofs/Typing.lean),
`Derives` has two independent introduction rules. Each literal inhabits
`Bool`. There is no rule for `Empty`.

```text
For every term t and type A,
    check(t, A) = true  ↔  Derives(t, A).
```

`Kernel.sound` establishes the forward direction, so every acceptance has
a derivation. `Kernel.complete` establishes the reverse direction, so a
checker that rejects everything fails. `Kernel.no_empty` excludes a closed
derivation at `Empty` by inspection of the rules. `Kernel.reject_empty`
then follows from soundness.

## Which code did we verify?

1. The [native caller](tests/kernel.jh) imports `kernel.typing` and calls
   [`typing.check`](kernel/typing.jh) directly. The driver checks the
   compiler's dependency manifest. The import must resolve to that exact
   file and the checker has no explicit imports. The driver also rejects
   additional Jihoo files under `kernel/` until coverage is extended.
2. Lean's `include_str` reads the Jihoo file on every run. An elaborator
   proposes an ordered list of match arms. For each pattern, both possible
   Boolean results are candidates. The elaborator reads the decision from
   the source without consulting `Derives`.
3. `Kernel.exact_source` proves that rendering those arms with the enum
   declarations, function signature and match produces the entire source
   string. Lean checks the equality by kernel reduction. An omitted arm,
   an extra helper or unsupported code cannot silently disappear.
4. `Kernel.run` takes the first matching arm. A missing match yields
   `none`. `Kernel.total` proves that every input has an answer, allowing
   `Kernel.check` to extract the Boolean without a default.
5. `Kernel.verified` joins the source equality, evaluation result and
   equivalence with `Derives` in one theorem. The native run separately
   checks that the compiled program behaves as expected on every input.

The supported source syntax is deliberately small. It consists of the
two enums and a single match on a pair with literal results. Arm order
and results can change. Even a comment or a spacing change outside the
renderer fails the source equality. Extend the syntax and its interpretation
together when a new rule needs more expressive code.

## Trusted assumptions

The proof relies on Lean's kernel and the source text supplied by
`include_str`. The interpretation assumes Jihoo gives these constructors,
pair patterns, ordered matches and Boolean literals the meanings used by
`Arm.line` and `run`. The source equality checks the proposed syntax
independently of the extraction algorithm.

The verification command relies on the file system, the driver and the
compiler's report of module resolution. Compilation, the runtime and
hardware remain trusted for native execution. The theorem covers this
source fragment. Correctness of code generation and results about larger
type theories remain open.

The audit at the end of the Lean file checks transitive axiom dependencies.
The typing, totality and rejection results use no axioms. Only
`exact_source` and `verified` may use propositional extensionality
(`propext`) through the string operations. An incomplete proof, a new
axiom or a missing audit result fails verification.

## How to test the first proof

In a disposable checkout, keep the specification and proof fixed. Change
`(True, Empty) => false` to `(True, Empty) => true` in `kernel/typing.jh`.

```sh
./dev --fast
out/dev-jihoo run --no-cache -I . tests/kernel.jh
./verify --proof-only
```

The native caller must compile and print `true`, `true`, `true`, `false`
on separate lines. Lean must reject the `empty.tru` case of `Kernel.sound`.
A failed compilation or example alone leaves the experiment incomplete.
Restore the decision and run `./verify` again. The [kernel workflow](.github/workflows/kernel.yml)
also exercises the bad decision on pull requests and pushes to `main`.

## Feedback time

One x86_64 Linux run with Python 3.15.2, Lean 4.36.0 and Jihoo 0.1.0-dev
took **6.75 s** from a clean checkout with Lean already installed. This
included building the host compiler. Swapping the `(False, Bool)` and
`(True, Empty)` arms took **1.31 s** from saving the edit through the end
of `./verify`, including source reflection and native execution. The arms
are disjoint, so the edit changes the checked text and preserves the result.
These are observations on one machine.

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
