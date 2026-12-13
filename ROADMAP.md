# jihoo3 roadmap

**Now** · The Jihoo compiler is ready. Kernel development has yet to
begin. There are no verified typing rules in this repository.

**Next** · Choose one judgment, implement its decision procedure in Jihoo
and check a theorem about that exact implementation. Stop there long
enough to demonstrate that a wrong rule breaks verification.

## First milestone — one judgment

A candidate is a language with the closed terms `true` and `false` and the
types `Bool` and `Empty`. Both terms inhabit `Bool`. No term inhabits
`Empty`. This gives a meaningful rejection case without binders, reduction,
universes, a parser or a new compiler command.

| Proposed input | Expected result |
| --- | --- |
| `true` at `Bool` | Accept |
| `false` at `Bool` | Accept |
| `true` at `Empty` | Reject |
| `false` at `Empty` | Reject |

The first change is complete when all of the following hold.

- An independent typing judgment specifies the rules. The Jihoo checker
  used by the examples is the one the proof covers.
- A machine-checked theorem relates acceptance to derivability for every
  term and type in the fragment. Derive rejection at `Empty`. Include
  positive evidence so that rejecting everything cannot pass.
- One documented command runs the examples and proofs from a clean
  checkout. Record the tool versions, assumptions and time for a second
  run after a small edit.
- With the specification fixed, temporarily allow `true` at `Empty`.
  Confirm that the theorem fails on the changed checker, even if all
  example tests are skipped. Restore the checker and verify again.

The [FVDD guide](FVDD.md) explains how to keep that connection intact.
The first milestone is a proposal. It has no implementation here yet.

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
