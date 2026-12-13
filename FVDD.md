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

## Typing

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

## Weakening by one assumption

Prepending a type B to Γ introduces a new variable at position zero.
`Shift(t, u)` specifies how the old term changes. It relates each literal
to itself and `Var(n)` to `Var(n + 1)` for natural n. `Kernel.weakening`
uses the existing `Lookup.there` rule to transport a derivation into
`B :: Γ`. `Kernel.Shift.reflect` recovers the old derivation from the
shifted one. Both results hold for arbitrary lists.

The [public shift](kernel/typing.jh) operates on syntax alone. For
example, `weaken(Var(0))` returns `Some(Var(1))` even if the original
context was empty. A caller can check the result in the extended context.
`Kernel.check_weaken` proves the connection.

```text
If length(Γ) < 2^63 - 1, then for every B, t and A,
    check_in(Γ, t, A) = true
      ↔  there is a u with weaken(t) = Some(u)
         and check_in(B :: Γ, u, A) = true.
```

The length condition leaves room for one new assumption. Every accepted
term then has a successful shift that preserves its type. The reverse
direction prevents the new assumption from capturing a free variable.
See the [worked example](ROADMAP.md#third-milestone--weakening).

`Kernel.weaken_iff` characterizes the shift even on unchecked terms.
`weaken(t)` returns `Some(u)` exactly when `Shift(t, u)` holds and the
output fits in `i64`. Negative indices and `2^63 - 1` return `None`.
Shifting `2^63 - 2` yields `2^63 - 1`. That index fits in `i64` but
cannot name a slot in a representable slice.

## Substitution at index zero

To discharge the first assumption of `A :: Γ`, supply a replacement `r`
of type `A` in Γ. The [Jihoo function](kernel/typing.jh) takes just the
body `t` and `r`. The caller checks the replacement's type with `check_in`.
[The worked example](ROADMAP.md#fourth-milestone--substitution-at-index-zero)
shows why this premise matters.

The independent relation `Subst(t, r, u)` has two rules.

- At `Var(0)` the result is `r`, provided any variable index in `r` is
  nonnegative.
- If `Shift(u, t)` holds, substituting into `t` gives `u`. This keeps
  literals unchanged and takes `Var(n + 1)` to `Var(n)` for natural `n`.

A negative body index returns `None`. A negative replacement index causes
failure only when the body uses it. Scope is a separate question. For
example, replacing `Var(0)` with `Var(3)` returns `Some(Var(3))` even
when the smaller context is empty.

`Kernel.substitution` transports the typing derivation. At index zero it
uses the derivation of `r`. At a higher index it removes one `Lookup.there`
step. `Kernel.check_substitute` transfers the result to the source.
`Fits(t)` means any index in `t` fits in `i64`, which holds for all
Jihoo terms by construction.

```text
For every t satisfying Fits(t), if check_in(Γ, r, A) = true,
    check_in(A :: Γ, t, B) = true
      ↔  there is a u with substitute(t, r) = Some(u)
         and check_in(Γ, u, B) = true.
```

The forward implication includes successful substitution. The converse
uses `Kernel.Derives.unique` at index zero. If `r` has both type `A` and
type `B` in Γ, the two types coincide in this fragment. Revisit that
argument when adding typing rules.

`Kernel.substitute_iff` characterizes successes by `Subst`, including on
unchecked input. `Kernel.substitute_weaken` proves that whenever
`weaken(t) = Some(u)`, substituting into `u` returns `Some(t)` for
every replacement. The shifted term cannot refer to the new assumption.

## Which code did we verify?

1. The [native caller](tests/kernel.jh) imports [`kernel.typing`](kernel/typing.jh)
   directly. The driver checks the compiler's dependency manifest. The
   import must resolve to that exact file and the checker has no explicit
   imports. Additional Jihoo files under `kernel/` fail verification until
   coverage is extended.
2. Lean's `include_str` reads the Jihoo file on every run. An elaborator
   proposes a `Program` with the literal arms, ordered guards and shift
   increment. For substitution it reads both comparisons with zero, the
   argument returned at index zero and the decrement. It uses none of
   `Derives`, `Shift` or `Subst` to select these values.
3. `Kernel.exact_source` proves by reflexivity that rendering the program
   reproduces the entire source string. The renderer includes the enum
   declarations, derived equality, signatures, matches and empty-context
   wrapper. A quick comparison reports unsupported edits. The elaborator
   supplies `Eq.refl source` and Lean's kernel checks that `render program`
   is definitionally equal to `source`. This avoids reducing the whole
   rendering twice.
4. `Kernel.run` takes the first matching literal arm. The variable pattern
   is disjoint from the literal patterns. `Kernel.evalGuards` interprets
   `&&` from left to right. After a false test it skips the remaining
   tests. Reading a missing slot produces `none`, distinct from a normal
   rejection `some false`. `Kernel.total` lets `Kernel.checkIn` extract
   the Boolean without a fallback.
5. `Kernel.runWeaken` distinguishes a normal `None` result from arithmetic
   overflow. `Kernel.weaken_total` excludes overflow for every input.
   `Kernel.weaken_index` shows that the increment is exactly one and
   `Kernel.weaken_i64` connects successful variable shifts to addition
   on Lean's signed 64-bit integers.
6. `Kernel.runSubstitute` interprets the ordered match. `Kernel.substitute_total`
   excludes arithmetic failure on representable bodies. For positive
   indices, `Kernel.substitute_index` proves the result is the predecessor
   and `Kernel.substitute_i64` relates it to signed 64-bit subtraction.
   `Kernel.substitute_fits` shows the result fits if both inputs fit.
7. `Kernel.verified` combines source equality, evaluation, typing,
   weakening and substitution in one theorem. The native cases exercise
   both `i64` boundaries, free variables and open replacements.

The supported syntax is deliberately small. Literal arms can change order
and result. The variable arm accepts conjunctions of `i >= 0`, `i < ctx.len`
and `ctx[i] == ty`. The shift supports `i >= 0` and `i < N` guards
with a decimal bound and a decimal increment. Substitution supports
`i < 0`, `i > 0` and `i != 0` comparisons, either argument as the head
result and a decimal decrement. Changes outside the renderer, including
comments or extra spaces, fail source equality. Extend syntax and
interpretation together when a rule needs more expressive code.

## Trusted assumptions

The proof relies on Lean's kernel and the source text supplied by
`include_str`. The source interpretation assumes Jihoo's ordered pattern
matching and guards, `Option` constructors, derived equality on `Ty`,
decimal literals, signed comparisons, addition, subtraction, zero-based
indexing and [short-circuit evaluation](docs/language/syntax.md) have
the meanings used in the model. A valid slice corresponds to a list in
the same order, with a nonnegative length representable as `i64`.
The caller supplies the context slices.

The source model uses mathematical integers and checks arithmetic results
against the signed 64-bit range. `Kernel.index_limits` identifies both
endpoints with Lean's `Int64` limits. Since executed additions and
subtractions stay in range, the [checked and release modes](docs/language/from-rust.md#integers)
agree on these operations.

The driver relies on the file system and the compiler's report of module
resolution. Compilation, runtime behavior and hardware remain trusted for
native execution. The theorem covers the source fragment. Correctness of
code generation and results about larger type theories remain open.

The Lean file audits transitive axiom dependencies, including those of
helper lemmas. Every audited result has an empty axiom list. An incomplete
proof, any axiom dependency or a missing final audit fails verification.

## How to test the proofs

In a disposable checkout, make one edit to `kernel/typing.jh` and keep
the proof and specification fixed. Run the native and proof checks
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
| Replace `i + 1` with `i + 0` | Variable resolves to the new assumption | `Kernel.weaken_index` |
| Delete ` && i < 9223372036854775807` | Integer overflow | `Kernel.weaken_total` |
| Return `Some(term)` instead of `Some(replacement)` | Replacement ignored | `Kernel.substitute_iff` |
| Replace `if i < 0` with `if i != 0` | Valid open replacement rejected | `Kernel.substitute_iff` |
| Replace `i - 1` with `i - 0` | Substitution fails to undo weakening | `Kernel.substitute_index` |
| Replace `if i > 0` with `if i != 0` | Integer overflow at the minimum index | `Kernel.substitute_total` |

For each edit `Kernel.exact_source` must still pass. A compilation failure
or a failed example alone leaves the experiment incomplete. Restore the
source before the next edit and run `./verify` again at the end. The
[kernel workflow](.github/workflows/kernel.yml) checks all ten failures
on pull requests and pushes to `main`. It also runs the unmodified native
cases with `--release`.

## Feedback time

On x86_64 Linux with Python 3.15.2, Lean 4.36.0 and Jihoo 0.1.0-dev, one
clean checkout took **6.33 s** including the compiler build. Lean was
already installed. With the compiler ready, changing `i - 1` to `i - 0`
in `substitute` took a median **0.92 s** to fail `Kernel.substitute_index`.
Restoring `i - 1` took **0.99 s** to pass the proofs and native cases.
Both medians cover five edit and repair cycles on one machine, timed
from saving the file until `./verify` exited.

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
