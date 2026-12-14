# Function extensionality and small cubical path experiments

This standalone Jihoo checker accepts a closed witness for dependent function
extensionality. The family may depend on the ordinary argument `x`, but not
on the path dimension; `Path` is homogeneous.

```text
funext :
  (A : U0) -> (B : A -> U0) ->
  (f : (x : A) -> B x) -> (g : (x : A) -> B x) ->
  ((x : A) -> Path (B x) (f x) (g x)) ->
  Path ((x : A) -> B x) f g

funext = lambda A B f g h -> line i -> lambda x -> (h x) @ i
```

There is no funext primitive or axiom. At the endpoints the witness
reduces to `lambda x -> f x` and `lambda x -> g x`; typed Pi-eta
compares them with `f` and `g`.

## Further experiments

- **Symmetry:** `line i -> p @ (~i)` reverses an arbitrary path. Dimension
  reversal exchanges endpoints and computes `~(~i) = i` even for abstract `i`.
- **Composition:** a primitive homogeneous open-square filler computes on
  three faces. Put `p : Path A x y` on the bottom, constant `x` on the
  left, and `q : Path A y z` on the right. Its top is a path from `x`
  to `z`. The checker validates both bottom corners before accepting
  the filler. Off the given faces the filler remains symbolic.
- **Right unit:** when the right face is constant `y`, the square witnesses
  a path from `p` to `p` followed by reflexivity. These two paths are
  not treated as definitionally equal. Typed Path-eta compares paths at
  a fresh dimension, and filler congruence compares the bottom, both
  side bodies, and both coordinates.

For the analogous constructions, see the
[Cubical Agda manual](https://agda.readthedocs.io/en/v2.6.4.3/language/cubical.html).

## Reproduce

```sh
./dev --fast
out/dev-jihoo run experiments/funext/main.jh
out/dev-jihoo test experiments/funext/main.jh
```

The demo checks closed function extensionality, composition, and right unit.
The 19 tests also cover independent identity/reflexivity/congruence proofs,
scope and substitution, dimension reversal, rejected square gluings, and
bad witnesses. In temporary copies, removing filler congruence or Path-eta
rejects the valid right-unit witness. Treating paths of the same type as
equal without inspecting their interiors admits an invalid constant square.

## Trust and scope

The checker body is 344 physical lines (320 excluding blank lines and
full-line comments), excluding helpers that construct fixtures, the demo, and
tests. It is written in Jihoo and does not invoke Lean at runtime. The
homogeneous filler is a new primitive, not a theorem derived from earlier
path rules. This prototype does not implement PathP, transport, arbitrary
face formulas, univalence, or complete conversion. The tests do not prove
the checker's soundness. The verified kernel and its proof gate are unchanged.
