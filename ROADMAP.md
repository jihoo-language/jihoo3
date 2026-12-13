# jihoo3 roadmap

**Now** · The [closed checker](kernel/typing.jh) and its
[Lean proof](proofs/Typing.lean) cover a single typing judgment.
Run [`./verify`](verify) from the repository root to reproduce the result.

**Next** · Consider one variable rule. Keep the closed result available
as the empty-context case. The kernel has no variables or binders yet.

## First milestone — one judgment

The language has two closed terms and two types. The independent
`Derives` relation has one introduction rule for each Boolean literal.
There is no reduction or conversion.

| Term | Requested type | `typing.check` |
| --- | --- | --- |
| `true` | `Bool` | Accept |
| `false` | `Bool` | Accept |
| `true` | `Empty` | Reject |
| `false` | `Empty` | Reject |

The first milestone is complete at the source level.

- `Kernel.verified` links the complete Jihoo file to an ordered match,
  proves that evaluation returns a result for every input and relates
  acceptance to derivability in both directions.
- `Kernel.no_empty` excludes every closed derivation at `Empty`.
  `Kernel.reject_empty` transfers that result to the checker.
- The [native caller](tests/kernel.jh) exercises all four inputs. The
  [kernel workflow](.github/workflows/kernel.yml) also changes the
  decision on `true` at `Empty` and requires the proof to fail with
  the example checks disabled.

See [FVDD](FVDD.md) for the source interpretation, trusted assumptions,
measured feedback time and procedure for extending the result.

## Second milestone — one new rule

A useful next experiment is to add variables. Let a context list the
types of available variables. A variable is well typed exactly when its
index selects the requested type in that context. An out-of-range index
must fail.

This changes what we can claim about `Empty`. A variable can have type
`Empty` if the context assumes it. The original result must still hold
in the empty context. Generalize the checker theorem to contexts, recover
the first result and test both cases. Review the proof changes and the
time it took to check them before adding a binder.

If one rule requires reconstructing the entire proof, improve the
representation or lemmas before increasing the language's scope.

## Later questions

These are research directions. Choose one only after the preceding
extension has a checked result.

| Question | Evidence to develop with the rules |
| --- | --- |
| What happens when a context grows? | Scope, renaming and weakening |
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
