# Working in jihoo3

Read the [current milestone](ROADMAP.md) before planning kernel work.
The kernel checks Boolean literals and variables. Keep the closed checker
as the empty-context case. An open context may assume `Empty`. Prepending
a type shifts old variables by one. Substitution removes the first
assumption and takes a replacement from the smaller context. Recheck
both operations when changing term syntax or indexing. Keep ordinary
compiler changes separate from new proof rules.

## When changing the kernel

Follow [formal verification-driven development](FVDD.md). Run `./verify`
from the repository root when changing the kernel, the proof or their
connection. `./verify --proof-only` isolates the proof from example execution.

Keep the decision procedure in `kernel/`, the specification and proof in
`proofs/` and callers in `tests/`. The [verification command](verify)
checks the kernel file list and module resolution. Extend the proof
coverage with each new source file. Keep the host compiler build
independent of the proof tools.

- Pick one judgment or one extension. State the claim and assumptions
  before writing the rule. Check whether existing rules already suffice.
- Prove a property of the checker that callers actually use. Identify
  the source definition and how the proof refers to it. Keep the
  specification independent of the checker's implementation.
- Include the rule, machine-checked proof, positive and negative cases,
  and a repeatable verification command in the same change. Recheck
  earlier results. When wiring up a new proof path, [show that a wrong
  decision breaks the proof](FVDD.md#how-to-test-the-proofs) with
  the specification fixed. Record the time to recheck after an edit.
- If a proof is missing or a trusted assumption changes, report precisely
  what remains open. Resolve it or reduce the scope before starting
  another rule. Never count a skipped proof as a pass.
- Update the roadmap with demonstrated results. Keep proposed features
  clearly marked until the corresponding implementation and proof exist.

Passing the compiler's borrow and effect checks does not establish
a theorem about the type theory kernel.

## When changing the compiler

Use [the language differences](docs/language/from-rust.md) and
[grammar](docs/reference/grammar.md) before writing or reviewing Jihoo.
See [architecture](docs/internals/architecture.md) for pass boundaries.

Keep `compiler/`, Jihoo development scripts and their library dependencies
compatible with [the seed](bootstrap/VERSION). Run the smallest relevant
checks from the repository root on glibc Linux, x86_64 or aarch64.

```sh
./dev check compiler/main.jh
./dev
out/dev-jihoo fmt compiler/main.jh --check
./dev test tests/run/basics.jh tests/fail/borrow_mut_twice.jh
```

Use `fmt FILE --write` on edited Jihoo files. Pair a new diagnostic with a
failure case. For ownership, drop or standard library changes, exercise
the affected program under Valgrind at `-O0` when available. See
[testing](docs/internals/testing.md) for test conventions, tool
dependencies and explicit pre-push validation. Avoid bootstrapping or
running whole suites during routine iteration.

## Documentation

Write documentation and source comments in English. Register pages in
[docs/README.md](docs/README.md). Keep the README focused on what works
today, the roadmap on what comes next, and the FVDD guide on how claims
are checked. Check relative links when moving pages. Documentation-only
changes need no compiler build.
