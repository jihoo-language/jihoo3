# jihoo3 roadmap

**Now** · The [kernel](kernel/typing.jh) checks Boolean literals and
variables, weakens terms and substitutes for the first assumption. Run
[`./verify`](verify) to check the [proofs](proofs/Typing.lean) and
[native cases](tests/kernel.jh).

**Next** · Consider substitution under one more assumption. There are no
binders, reduction rules or conversion checks yet.

## First milestone — closed terms

`typing.check(term, ty)` checks a term with no assumptions. The original
four decisions remain covered by the proof and the [native cases](tests/kernel.jh).

| Term | Requested type | Decision |
| --- | --- | --- |
| `True` | `Bool` | Accept |
| `False` | `Bool` | Accept |
| `True` | `Empty` | Reject |
| `False` | `Empty` | Reject |

`Kernel.closed_iff` recovers this result as the empty-context case of
the general theorem. `Kernel.no_empty` and `Kernel.reject_empty` still
exclude every term at `Empty` in the empty context, even after adding
variables to the syntax.

## Second milestone — variables

`typing.check_in(ctx, term, ty)` checks a term in a context. Position zero
is the first assumption. The independent `Lookup` relation describes
the first position and how to step past one assumption.

| Context | Term | Requested type | Decision |
| --- | --- | --- | --- |
| `[]` | `Var(0)` | `Empty` | Reject |
| `[Empty]` | `Var(0)` | `Empty` | Accept |
| `[Empty, Bool]` | `Var(0)` | `Bool` | Reject |
| `[Empty, Bool]` | `Var(1)` | `Bool` | Accept |
| `[Empty, Bool]` | `Var(-1)` or `Var(2)` | Either | Reject |

`Kernel.variable_iff` characterizes variable acceptance by a nonnegative
index, a strict upper bound and the requested type at that position.
`Kernel.assume_empty` shows why the first milestone's exclusion of `Empty`
requires a closed context.

## Third milestone — weakening

Prepend a type to a context. The new assumption has index zero and all
old variables move one position to the right. `typing.weaken(term)`
performs that shift. It leaves literals unchanged and returns `None` for
negative indices and the largest `i64`. It takes no context, so callers
use `typing.check_in` to check scope and type.

| Context | Candidate at `Empty` | Decision |
| --- | --- | --- |
| `[Empty]` | `Var(0)` | Accept |
| `[Bool, Empty]` | `Var(0)` | Reject |
| `[Bool, Empty]` | `Var(1)` after weakening | Accept |

`Kernel.weakening` derives the structural result using `Lookup.there`.
No typing rule was added. `Kernel.check_weaken` proves that when the
extended length fits in `i64`, the public shift succeeds on every accepted
term and preserves its type. Conversely, a shifted term can only pass
a type check that the original term also passed.

## Fourth milestone — substitution at index zero

`typing.substitute(term, replacement)` removes the first assumption.
Check the replacement at the removed type in the smaller context first.
For example, `True` has type `Bool` in `[Empty]`, so it can discharge
the first assumption of `[Bool, Empty]`.

| Body in `[Bool, Empty]` | Result in `[Empty]` | Type before and after |
| --- | --- | --- |
| `Var(0)` | `True` | `Bool` |
| `Var(1)` | `Var(0)` | `Empty` |
| `False` | `False` | `Bool` |

The premise matters. `Var(0)` has type `Empty` in `[Empty]`. Replacing it
with `True` still returns `Some(True)`, but `check(True, Empty)` rejects
the result. Substitution alone cannot check the replacement's type.

`Kernel.substitution` proves preservation using the existing typing
rules. `Kernel.check_substitute` relates the two checking decisions in
both directions. `Kernel.substitute_weaken` shows that substituting
after a successful shift recovers the original term for any replacement.

`Kernel.verified` connects all four operations to the entire Jihoo
source. The [kernel workflow](.github/workflows/kernel.yml) exercises
both arithmetic modes and checks that ten deliberate errors break the
proofs. See [FVDD](FVDD.md#substitution-at-index-zero) for the exact
claim, malformed inputs, trusted assumptions and feedback time.

## Next experiment — substitution under one assumption

Consider removing `A` from `B :: A :: Γ` while keeping `B` at index zero.
A replacement from Γ must be weakened before insertion in `B :: Γ`.
For example, take `A = Empty`, `B = Bool` and Γ = `[Empty]`. To replace
`Var(1)` with Γ's `Var(0)`, shift the replacement to `Var(1)` in
`[Bool, Empty]`. Inserting it unchanged would capture it at `Bool`.
Prove that this step preserves typing before introducing a binder.

## Later questions

These are research directions. Choose one only after the preceding
extension has a checked result.

| Question | Evidence to develop with the rules |
| --- | --- |
| Which changes of context preserve typing? | Well-scoped renamings and their composition |
| How should it bind and apply functions? | Capture-avoiding substitution and preservation for each reduction rule |
| When may types depend on terms? | Well-formed families, substitution through types and a justified conversion check |
| How should paths compute? | Dimension substitution and endpoint equations, starting with one path rule |

Each row may take several increments. A working example of a path or a
dependent function is useful only once the rules behind it have their
own evidence. Syntax, tactics, editor integration and code extraction
can wait for a checked interface.

## Two possible applications

Revisit the following problems once the kernel can express the required
judgments. Neither is a prerequisite for starting the kernel.

- **Slice bounds.** A position in `Fin(n)` carries evidence that it is
  below `n`. A lookup also needs a connection between `n` and the actual
  slice length. For a row-major offset, justify both the shape equation
  and the arithmetic used to compute the offset.
- **Arena identity.** Two arenas can have equal lengths and hold the
  same element type. A bound alone cannot tell their IDs apart. A
  replacement for closed worlds would need a fresh identity for each
  arena, a scope that prevents IDs from escaping and a proof that
  appending preserves the validity of earlier IDs. The existing
  [`Arena(T)`](docs/language/data-oriented.md#arenas-and-ids) checks
  the element type at compile time and the position at runtime.
