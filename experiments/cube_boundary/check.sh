#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
export JIHOO_PATH="$PWD/lib"

dir=experiments/cube_boundary
compiler=out/dev-jihoo
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

"$compiler" fmt "$dir/inspect.jh" --check
"$compiler" test "$dir/inspect.jh"
"$compiler" build "$dir/inspect.jh" -o "$work/cube-inspect"

run_case() {
    local actual=0
    local expected=$1
    shift
    "$work/cube-inspect" "$@" > "$work/stdout" 2> "$work/stderr" || actual=$?
    if [[ $actual != "$expected" ]]; then
        printf 'expected exit %s, got %s: %s\n' "$expected" "$actual" "$*" >&2
        cat "$work/stdout" "$work/stderr" >&2
        return 1
    fi
}

run_case 0 inspect "$dir/square.boundary"
grep -Fx 'boundary: complete and compatible' "$work/stdout"
grep -Fx 'interior: unspecified' "$work/stdout"

run_case 0 inspect "$dir/draft.boundary"
grep -Fx 'boundary: compatible but incomplete' "$work/stdout"
grep -Fx 'top-right (1,1) [checked]: open (horizontal ?, vertical 1)' "$work/stdout"

run_case 1 edit "$dir/square.boundary" top 10
grep -Fx 'bottom-left (0,0) [cached]: match (0)' "$work/stdout"
grep -Fx 'top-right (1,1) [checked]: conflict (horizontal 0, vertical 1)' "$work/stdout"

run_case 0 edit "$dir/draft.boundary" top 10 top 11 right '?'
grep '^boundary:' "$work/stdout" > "$work/status"
printf '%s\n' 'boundary: conflicting' 'boundary: complete and compatible'     'boundary: compatible but incomplete' > "$work/expected"
diff -u "$work/expected" "$work/status"

run_case 2 edit "$dir/square.boundary" top 10 left typo
test ! -s "$work/stdout"
grep -Fx 'expected ?, 00, 01, 10, or 11; got typo' "$work/stderr"

printf 'top = ?\ntop = 11\n' > "$work/bad.boundary"
run_case 2 inspect "$work/bad.boundary"
grep -Fx 'line 2: duplicate edge top' "$work/stderr"
