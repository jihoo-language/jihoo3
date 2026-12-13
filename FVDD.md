# Formal verification-driven development

In jihoo3, a kernel rule and the proof that justifies it are one change.
Start while a reader can still see the whole checker at once. Keep the
interval between changing a rule and checking its consequences short.

This is the development plan for the [first kernel](ROADMAP.md).
Today the repository contains the host compiler and no proof checker.
There is no proof command to run yet.

## What needs a proof?

Suppose a program constructs a derivation of a statement about array
bounds. That derivation exercises the checker on one statement. A theorem
about the checker must explain **every** successful result, including
results on inputs nobody thought to test.

For a first closed language, let `Derives(t, A)` be an independently
defined typing judgment. The first implementation theorem can be stated
as follows.

```text
For every term t and type A,
    check(t, A) = accept  ↔  Derives(t, A).
```

The forward direction rules out accepting a term without a derivation.
The reverse direction rules out silently rejecting valid terms. The
equivalence still leaves the rules themselves open to question. Prove
a separate consequence, such as the absence of a closed inhabitant of
`Empty`.

As the language grows, give each claim a precise scope. A theorem about
typing alone leaves questions about computation, consistency, termination
and canonicity open. If a resource limit can stop a check, state exactly
what the theorem assumes about that outcome.

## One change at a time

1. **State the claim.** Write down the new judgment, its assumptions,
   one acceptance and one rejection. List the earlier results that might
   change. Try a derivation using existing rules first.
2. **Implement the smallest rule.** Keep the entry point used by callers
   visible. When a front end constructs terms or proposes a derivation,
   have the kernel check the evidence before accepting it.
3. **Prove the claim.** Connect the implementation to the independent
   rules. Extend the affected proofs, including any lemmas about binding,
   substitution or computation. Check the previous results again.
4. **Challenge the connection.** Temporarily accept the known bad case
   in the Jihoo checker. Keep the specification and proof fixed. Run
   the proof independently of the examples, then restore the checker
   and rerun verification.
5. **Record the result.** Name the source entry point, checked theorems,
   trusted assumptions, command and measured time. Explain which cases
   remain outside the claim. Only then move to the next rule.

If the proof stalls, shrink the change or reconsider the rule. Keep the
last verified fragment usable while working on the next one.

## Which code did we verify?

Trace a successful check from the caller to the decision it relies on.
Every way to return success must be covered by the stated theorem or
explicitly excluded from the verified interface. A second, unchecked
success path would invalidate the claim about the whole interface.

One possible starting point is to reflect a small, pure subset of Jihoo
into Lean. If that approach is chosen, the verification command should
regenerate its inputs from the source that the Jihoo compiler actually
loads. An unsupported operation, an unexpected import or an outdated
generated definition should stop verification. A hand-maintained copy
can drift even when the two versions pass the same examples.

Document what the translation assumes. A proof about a reflected
definition still relies on the translator unless its correspondence
with Jihoo has also been proved. State what is trusted about the proof
assistant, axioms, compiler, runtime and machine arithmetic. Audit the
assumptions of the published results, including those used by helper
lemmas. A placeholder or an axiom restating the claim leaves it open.

## How to test the first proof

For the [proposed closed language](ROADMAP.md#first-milestone--one-judgment),
change just the decision on `true` at `Empty`. Run the same verification
command with a way to select the proof step on its own. That step must
still refresh the implementation from source.

| Observation after the edit | What it establishes |
| --- | --- |
| Jihoo accepts the changed source and returns `accept` on the bad input | The decision used by the caller changed. |
| The prover sees the changed decision and can still load the independent rules | The implementation reached the proof without changing the specification. |
| The forward implication fails at the changed case | The proof detects an unsound decision. |
| Restoring the source makes the theorem check again | The check is reproducible. |

A syntax error, a failed example or a stale-file warning alone leaves
this experiment incomplete. If verification still passes, trace the
source and helper definitions used by the prover before adding any rule.

## Fast feedback

Give the first rule a single reproducible verification command. It should
run the Jihoo cases, refresh the implementation seen by the prover, check
all affected theorems and report failures with a nonzero exit status.
Measure a clean run and an incremental run after editing the checker.
Time the edited run from the source change through the final proof check,
including translation. If feedback is already slow on one rule, fix that
cost while the checker is small.

Keep compiler-only development offline. Once kernel work begins, run the
same verification on changes to the kernel, its dependencies, translation
and proofs. A passing compiler test suite by itself makes no claim about
a future type theory kernel.
