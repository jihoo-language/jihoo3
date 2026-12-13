# jihoo3

jihoo3 starts with a working, self-hosted Jihoo compiler. The next project
is a small type theory kernel whose implementation and formal proofs grow
one rule at a time.

**Current status.** The compiler builds and runs Jihoo programs. There is
no type theory kernel, proof language or formal verification job in this
tree yet. You can develop the compiler offline without a proof assistant.

[Roadmap](ROADMAP.md) · [Formal verification-driven development](FVDD.md) ·
[Compiler documentation](docs/README.md) · [Contributor guide](AGENTS.md)

## Run a program

On x86_64 or aarch64 Linux with glibc, start in the repository root.

```sh
./dev
out/dev-jihoo run examples/hello.jh
```

The example prints `Hello, jihoo!`. The launcher verifies the
[bundled seed](bootstrap/README.md) and builds `out/dev-jihoo` from
[the compiler sources](compiler/main.jh). It needs Bash, GNU coreutils,
awk, tar, gzip, flock and taskset. The native backend and linker are built in.

To try a successful program and an expected borrow error, run the two
[focused cases](docs/internals/testing.md#focused-local-feedback) together.

```sh
./dev test tests/run/basics.jh tests/fail/borrow_mut_twice.jh
```

## What came over

The compiler, libraries, examples and tests come from jihoo2 at
`849a9b0ac3ffb4c29a99784855ad4ac58cbbf87e`, before its Cubical checker.
The [slice extent checker](compiler/extent.jh) comes from
`36a91e82f76453046ca55fe496cb1427f3e45cf8`. That version tests small
valuations directly, without the separate proof experiment. The production
extent algorithm is the same.

The executable keeps the name `jihoo` and compiler version `0.6.0`.
The [bootstrap archives](bootstrap/) retain their original checksums.
The source is distributed under [Apache-2.0](LICENSE).
