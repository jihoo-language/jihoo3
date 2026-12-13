# Proof-constrained synthesis development (PCSD)

Status: experimental proposal, not a replacement for [FVDD](FVDD.md).
The name describes a proposed workflow, not a claim of a novel synthesis algorithm.

## Motivation

FVDD already provides independent judgments, exact source coverage, soundness,
completeness, totality, axiom audits and mutation checks. Preserve these.
The hypothesis is that separating reusable mathematical proofs from concrete
implementation refinement will reduce rework as binders and dependent types arrive.

## Contract-first workflow

1. Freeze the intended judgment, representation domain, failure outcomes and
   acceptance criteria for one milestone in a reviewed contract.
2. State the algorithmic correctness and refinement obligations before choosing
   an implementation. Record dependencies and trusted assumptions.
3. Generate candidate Jihoo implementations and Lean proofs, manually or with
   agents. Synthesis here means candidate search, not a guaranteed automatic solver.
4. Reject candidates unless all obligations and the existing FVDD gate pass.
   Counterexamples and failed proof goals guide the next candidate.
5. Compare performance only among verified candidates. Keep the last verified
   fragment usable.

Specification changes require separate review. Implementation agents must not
weaken theorem statements, narrow domains, introduce axioms, skip checks or
modify the gate to make a candidate pass. Use reviewed contract revisions rather
than treating a hash alone as authorization.

## Refinement layers

- L0: independent declarative typing and equality judgments.
- L1: algorithmic judgments with soundness, completeness and termination proofs.
- L2: executable reference functions in Lean implementing L1.
- L3: semantics of the actual Jihoo source and a refinement proof against L2.
- L4: native execution; compiler correctness remains a separate long-term goal.

For representable inputs x and their abstract representation a, prove that
source evaluation returns a concrete result related to the reference result.
For a Boolean checker this means equal Boolean outcomes, plus absence of
unexpected evaluation failure. Explicit resource exhaustion must not be
identified with a logical rejection. Completeness is relative to the declared
fragment and resource domain; any restriction must be reviewed.

Compose refinement with the reference correctness theorem to recover the
existing public source-level guarantees. Do not infer native machine-code
correctness from source refinement.

## First pilot: existing weakening and substitution

Avoid introducing dependent types and a new verifier simultaneously.

- Reuse the independent Shift, Subst and Derives relations in proofs/Typing.lean.
- Factor pure reference operations and prove their relational specifications.
- Prove the existing source interpretation refines those operations, including
  negative indices, signed 64-bit boundaries, unused replacements and open terms.
- Retain Kernel.verified, exact source equality, the axiom audit and all ten
  existing mutation checks. No change to the public Jihoo API is required.
- Run ./verify and ./verify --proof-only, and confirm the existing mutation
  workflow still detects each intended semantic error.

Only after this pilot, consider a verified parser or a restricted AST-based
source bridge. It must account for the entire source, reject unsupported syntax,
and preserve source binding and execution semantics. Do not replace exact
source equality with an unchecked extractor or a partial AST comparison.

## Dependent-type extension

Introduce general renaming and simultaneous substitution with identity,
composition and lifting laws before adding binders. Prove preservation under
well-formed contexts and substitution. Add Pi formation, abstraction and
application in small reviewed increments; dependent codomain substitution
must be explicit. Design definitional equality and normalization together
with the chosen universe discipline. Prove conversion correctness and
termination for the actual fragment before claiming a decision procedure.
Do not carry over simple-type uniqueness or consistency results without
re-establishing their hypotheses.

## Agent coordination

A specification reviewer owns contract changes. Implementation and proof
workers may propose candidates against the same frozen contract. An independent
verification stage checks the exact candidate revision, theorem statements,
transitive axiom dependencies, source coverage and mutation results. Roles
are logical responsibilities, not a requirement for multiple agents.

## Evaluation and adoption

Compare FVDD and the pilot on the same baseline and equivalent tasks, with
the same toolchain and agent budget. Record elapsed time, agent tokens,
proof edits, verification latency, failed attempts and mutation detection.
Include a small semantic extension and an implementation-only refactor.
Report repeated trials and failures, not just the best run.

Adopt the extra layers only if they preserve the existing guarantees and
show a useful reduction in rework or development cost. The existing FVDD
feedback times are a baseline, not evidence that PCSD is faster.

This proposal changes documentation only. No implementation, proof, benchmark
or CI result is claimed.
