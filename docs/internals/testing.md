# Testing the Jihoo compiler

## Focused local feedback

Run commands at the repository root on x86_64 or aarch64 Linux with
glibc. The [launcher](../../dev) uses Bash, GNU coreutils, awk, tar,
gzip, flock and taskset. The [bundled seed](../../bootstrap/README.md)
supports ordinary checks and builds offline. Programs that link C
fixtures also need a system C compiler.

| To do this | Run |
| --- | --- |
| Check the compiler with the seed | `./dev check compiler/main.jh` |
| Build or refresh the development compiler | `./dev` |
| Run one program | `out/dev-jihoo run examples/hello.jh` |
| Check allowed and rejected `#[no_panic]` functions | `./dev test tests/run/no_panic.jh tests/fail/no_panic.jh` |
| Test private functions in a compiler module | `out/dev-jihoo test compiler/suggest.jh` |
| Preview the affected cases | `./dev test --list` |

Use exact cases during development. Without paths, `./dev test` selects
affected cases since the last successful selection. Its first run selects
the whole local set. A stem like `basics` can match several files.
Use `./dev test --all` for the uncached local set.

Commands serialize within one checkout. The default mode aims to use
half a CPU. Use `--fast` to remove pauses or set `JIHOO_THREADS` to
choose a CPU budget. The compiler and test runner built for local
iteration use tinyasm at `-O0`.

## Writing a case

- Put programs in `tests/run/`. Supply expected output with one `//> text`
  per line. Use `// exit: N` for a nonzero exit, `// args: a b` for arguments
  or `// link: tests/ffi/native.c` for a C input.
- Put programs that must fail in `tests/fail/`. Give at least one
  `// error: text`. Use `// no-error: text` to forbid a secondary diagnostic.
  Both `check` and checked `emit-mir` must reject the program.
- Use `tests/test/` to exercise files with `#[test]` functions. Tests beside
  a library implementation can access its private items.
- For a library or ownership change, build a representative executable
  with `out/dev-jihoo build -O0 FILE -o out/case` and run
  `valgrind --leak-check=full --error-exitcode=1 out/case`.

## Tool and case invalidation

The [build manager](../../scripts/dev_build.jh) records source contents,
import resolution, compiler identity, settings and executable hashes.
It keeps the previous tool if a build fails or its inputs change mid-build.
The [case selector](../../scripts/affected.jh) tracks loaded files,
including partial inputs from failing compilations, and linked fixtures.
The [runner](../../tests/runner.jh) can reuse eligible passing results.

A path-specific run leaves the affected baseline alone. Use explicit
paths when relying on runtime state the selector cannot observe. Local
builds set `JIHOO_PATH` to this checkout's `lib/`. For direct invocations
from a shell that has another checkout on `JIHOO_PATH`, unset it or use
`JIHOO_PATH="$PWD/lib"`.

## Continuous integration

On pull requests and pushes to `main`, the [compiler workflow](../../.github/workflows/compiler.yml)
verifies both seed archives and bootstraps on x86_64 Linux. It checks
formatting, runs selected programs and diagnostics with `out/jihoo` and
tests the language server and compiler service. The workflow lists the
exact commands to reproduce locally.

The [kernel workflow](../../.github/workflows/kernel.yml) runs
[`./verify`](../../verify) with the pinned Lean toolchain and repeats the
native cases with `--release`. Ten deliberate edits exercise the checker,
weakening and substitution. Each must compile, fail its native case,
pass source equality and break the expected proof. See
[FVDD](../../FVDD.md#how-to-test-the-proofs) for the edits and failures.

## Explicit validation before a push

For compiler code changes, finish focused work first. When preparing to
push, run the following once and review any formatting changes.

```sh
./dev --fast bootstrap
out/jihoo fmt compiler lib scripts --write
./dev --fast test --full
```

[Bootstrap](self-hosting.md#stages) compares compiler executables. The
`selfhost` suite compares objects and diagnostics for x86_64 and aarch64.
To isolate a suite, use `./dev --fast test --suite selfhost`. Other suites
are `format`, `check`, `run`, `test`, `fail`, `examples`, `lsp`, `backend` and `uefi`.

Full validation uses Python 3.11+, a C toolchain, binutils, GDB and
Node.js 24. To boot UEFI images on x86_64, provide `JIHOO_QEMU`,
`JIHOO_OVMF` and `JIHOO_UEFI_SHELL` with paths to QEMU, firmware and the
EFI shell. Without them, the UEFI suite only builds the images.

The optional `./dev --fast compat` builds the LLVM driver. To run its
native compatibility suites, supply LLVM 23, clang, lld and compiler-rt
and set `JIHOO_COMPAT=1`. These are separate from the normal build.

The compiler suites cover the host. Run `./verify` separately when
checking a change to the type theory kernel.
