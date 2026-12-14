# Function extensionality in a small Jihoo checker

This standalone experiment checks a closed witness for dependent function
extensionality. The family may depend on the ordinary argument `x`, but
not on the path dimension; `Path` is homogeneous.

```text
funext :
  (A : U0) -> (B : A -> U0) ->
  (f : (x : A) -> B x) -> (g : (x : A) -> B x) ->
  ((x : A) -> Path (B x) (f x) (g x)) ->
  Path ((x : A) -> B x) f g

funext = lambda A B f g h -> line i -> lambda x -> (h x) @ i
```

The proof and its statement are separate expressions built as core syntax in
the file. There is no funext opcode, axiom, or preinstalled proof. With `i`
abstract, the body at `x` has type `B x` by path application. For `i = 0`,
the body reduces to `lambda x -> f x` by the endpoint rule; Pi-eta compares it
with `f`. At `i = 1`, the same steps give `g`. Both endpoints are checked
as part of line introduction, not assumed from its declared type. The witness
follows [the usual Cubical Agda construction](https://agda.github.io/cubical/Cubical.Foundations.Prelude.html).

## Reproduce

```sh
./dev --fast
out/dev-jihoo run experiments/funext/main.jh
out/dev-jihoo test experiments/funext/main.jh
```

The demo prints one acceptance and two expected endpoint rejections.
The tests also reject using a term binder as a dimension or using an
out-of-scope index, and check capture avoidance with an open argument.
Deleting the endpoint-1 condition in a temporary copy makes the endpoint
regression fail, because the fixed-zero witness is then wrongly accepted.

## Trust and scope

The checker and demo are written in Jihoo, use its standard library, and
do not run Lean. The syntax is assembled in-process rather than read from
external proof files. Binding, Pi-eta, homogeneous path abstraction and
application, and endpoint computation are implemented directly. Fuel
exhaustion returns an error, not a logical refutation; conversion is
deliberately incomplete. The experiment does not implement PathP, transport,
composition, or univalence. Accepting a derivation in this checker does not
certify the checker or prove metatheorems such as consistency and canonicity.
Nothing in the verified jihoo3 kernel or its proof gate is changed.
