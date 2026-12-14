# Cube boundary workbench (jihoo3 experiment)

Assemble a square from four oriented edges. The edge file is allowed to be
unfinished. The workbench reports each joint independently and never confuses
a compatible boundary with a filled square. This lives outside the verified
kernel and does not require Lean.

## Try it

From the repository root:

```sh
./dev --fast
out/dev-jihoo run experiments/cube_boundary/inspect.jh -- \
    inspect experiments/cube_boundary/draft.boundary
out/dev-jihoo run experiments/cube_boundary/inspect.jh -- \
    edit experiments/cube_boundary/square.boundary top 10
```

The first command reports an incomplete boundary. The second shows both
values at the conflict, and marks the untouched bottom corners as cached:

```text
bottom-left (0,0) [cached]: match (0)
bottom-right (1,0) [cached]: match (0)
top-left (0,1) [checked]: match (1)
top-right (1,1) [checked]: conflict (horizontal 0, vertical 1)
boundary: conflicting
interior: unspecified
```

Try `edit ... top 10 top 11 right '?'` to watch the same session go from
conflicting to compatible and complete to compatible but incomplete. Edits
are previews in memory; they do not rewrite the file. Edit and save the text
file to persist a boundary. Exit codes describe the final result: 0 for a
compatible boundary (including incomplete ones), 1 for conflict, and 2 for
invalid input or usage.

## What gets checked

Each edge declares two endpoint **labels**, not a term or a proof of a path.
Use `bottom` and `top` from left to right, and `left` and `right` from bottom
to top. The first digit is the start. The labels are just `0` and `1`; an
edge written as `01` is not a claim that Boolean values are equal. Unknown
edges may be omitted or written as `?`. At every corner, the two incident
endpoint declarations either match, conflict, or leave the corner open. A
change rechecks only that edge's two corners.

This is a two-dimensional wiring experiment, not a type checker, a filling
algorithm, or a soundness proof. Matching corners do not prove the edges
are well-typed or that a filler exists. A useful follow-up is to swap the
uninterpreted labels for explicit restrictions of candidate terms, while
keeping a boundary report separate from an interior witness.

## Checks

```sh
bash experiments/cube_boundary/check.sh
```

The Jihoo tests exercise orientation, parser errors, and 12,500 deterministic
boundary edits (625 inputs × four edges × five replacements). Every incremental
result must match a fresh inspection and recheck exactly the incident corners.
The shell runner also exercises the native command, its output, and exit codes.
