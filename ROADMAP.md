# jihoo3 roadmap

**Now** · The [checker](kernel/typing.jh) decides a single typing judgment
for Boolean literals and variables. Its [Lean proof](proofs/Typing.lean)
covers all contexts in the source model. Run [`./verify`](verify) from
the repository root to reproduce the result.

**Next** · Consider weakening by one assumption. Keep binders, reduction
and conversion out of the next step.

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

`Kernel.verified` ties the whole Jihoo source to an evaluation that always
returns a Boolean and accepts exactly the derivable judgments. The
[kernel workflow](.github/workflows/kernel.yml) checks that wrong decisions
and an unsafe subscript break the proofs. See [FVDD](FVDD.md) for the
interpretation, trusted assumptions and measured feedback time.

## Next experiment — context extension

Prepending an assumption moves each existing variable one position to
the right. Show that shifting a well-typed term accordingly preserves
its type, and transfer the result to the public checker. Account for
representable lengths and indices before implementing a shift on `i64`.
Recheck the two milestones and measure the edit time before adding a
binder.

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
