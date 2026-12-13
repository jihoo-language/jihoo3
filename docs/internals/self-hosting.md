# Self-hosting the compiler

The compiler in [compiler/](../../compiler/) is written in Jihoo.
The development build uses a [pinned binary](../../bootstrap/README.md)
so a fresh checkout can build itself without a system Jihoo installation.

## Stages

| Stage | Built by | Purpose |
| --- | --- | --- |
| 0 | The bundled Jihoo 0.6.0 release | Start from a known host executable |
| 1 | Stage 0 | Compile this checkout for the first time |
| 2 | Stage 1 | Build the same sources with this checkout's compiler |
| 3 | Stage 2 | Repeat the build and compare every byte with stage 2 |

`./dev` prepares a fast development build at `out/dev-jihoo`.
For an explicit check, use `./dev --fast bootstrap`. It builds the three
stages at `-O2 --no-cache` with tinyasm and the built-in Linux linker.
The [manager](../../scripts/dev_build.jh) publishes `out/stage1` and
`out/jihoo` only after the comparison and input checks succeed.

Matching outputs show that this build reproduces itself. The seed, its
runtime and the host still have to be trusted. Keep compiler dependencies
within the language accepted by the pinned seed. A new feature can be
implemented and tested before the compiler itself starts using it.

## Native targets

The development compiler can also build a static Linux executable.

```sh
./dev
out/dev-jihoo build --freestanding --release compiler/main.jh -o out/jihoo-static
out/jihoo-static run --freestanding examples/hello.jh
```

See [profiles and targets](../language/profiles.md) and
[the command line](../reference/command-line.md) for UEFI, kaguyaOS
and cross-compilation options.

## WebAssembly

To compare the compiler built on Linux with its own rebuild under
WASI, use Node.js 24 and Python 3.11+ after `./dev`.

```sh
python3 tests/wasm_host.py --compiler out/dev-jihoo --selfhost
```

The test checks diagnostics and generated programs, then compares the
two compiler modules byte for byte. To include the optional LLVM IR
writer in a WASI compiler, build its entry point directly.

```sh
out/dev-jihoo build --target wasm32 --release --wasm-stack-size 33554432 -I compiler extras/llvm/compat.jh -o out/compat.wasm
```

See [running the compiler inside WASI](../language/webassembly.md#run-the-compiler-inside-wasi)
and [compiler testing](testing.md) for the host tools and ordinary checks.
