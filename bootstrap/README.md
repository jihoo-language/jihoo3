# Bootstrap seed

The two archives are the Jihoo 0.6.0 Linux builds from the
[jihoo2 release](https://github.com/jihoo-language/jihoo2/releases/tag/v0.6.0).
The host architecture selects the archive. [VERSION](VERSION) records the
seed version and [SHA256SUMS](SHA256SUMS) pins the original bytes.

From the repository root, verify the files with the following commands.

```sh
(cd bootstrap && sha256sum -c SHA256SUMS)
python3 tests/bootstrap_seed.py
```

The second check inspects the archive layouts and ELF architectures.
Neither command executes the bundled compilers. [The launcher](../dev)
checks the host archive before extracting the compiler. The development
manager uses the seed library, and the new compiler builds against the
library in this checkout.

Keep these inputs reproducible. A future seed change needs a version,
the original binaries for both hosts, verified checksums and a successful
[self-hosting check](../docs/internals/self-hosting.md).
