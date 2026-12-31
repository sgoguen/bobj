#!/bin/bash
# Unpacks web/dist/bobj-cli.tar.gz somewhere else and tries it.
set -euo pipefail
web=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
tar -xzf "$web/dist/bobj-cli.tar.gz" -C "$tmp"
cd "$tmp"
bobj() { node bobj-cli/bobj.cjs "$@"; }
fail() { echo "FAIL $1" >&2; exit 1; }
cat > ok.bob <<'B'
obj PEANO is sort N .
  op 0 : -> N .
  op s_ : N -> N [prec 1] .
  op _+_ : N N -> N .
  vars X Y : N .
  eq X + 0 = X .
  eq X + s Y = s (X + Y) .
end
red s s 0 + s 0 .
B
bobj ok.bob > out || fail "status of a good file"
grep -q '^result N: s (s (s 0))' out || fail "the result"
bobj < ok.bob | grep -q '^result N: s (s (s 0))' || fail "standard input"
bobj --json ok.bob | node -e '
  const l = require("fs").readFileSync(0, "utf8").trim().split("\n").map(JSON.parse);
  process.exit(l.length === 2 && l[1].key === "red" && l[1].rewrites > 0 && l[1].steps.length && !l[1].errors.length ? 0 : 1)' || fail "--json"
s=0; echo 'red nosuch .' | bobj > /dev/null || s=$?
[ $s = 1 ] || fail "status $s for an error in the text"
s=0; bobj no-such-file 2> /dev/null || s=$?
[ $s = 2 ] || fail "status $s for a missing file"
echo "ok   command line version"
