#!/bin/bash
# Pack the command line version into web/dist/bobj-cli.tar.gz, after build.sh.
set -euo pipefail
web=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
mkdir "$tmp/bobj-cli"
cp "$web/cli.cjs" "$tmp/bobj-cli/bobj.cjs"
cp "$web"/dist/engine/bobj.{js,wasm} "$web/site/output.js" "$tmp/bobj-cli/"
tar -czf "$web/dist/bobj-cli.tar.gz" -C "$tmp" bobj-cli
echo "Packed $web/dist/bobj-cli.tar.gz"
