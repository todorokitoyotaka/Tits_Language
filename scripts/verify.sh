#!/bin/sh
# Certify every example, let Lean check the certificates, and make sure that
# Lean also rejects a tampered one. Needs `lake build` to have run in lean/.
set -eu
cd "$(dirname "$0")/.."
cargo build --quiet
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
for f in examples/*.f1; do
    ./target/debug/tits certify "$f" > "$dir/$(basename "$f" .f1).cert"
done
cd lean
lake env lean --run Main.lean "$dir"/*.cert

# Drop the last item of a final net.
awk '{ l[NR] = $0 } END { for (i = 1; i <= NR; i++) if (i != NR - 1) print l[i] }' \
    "$dir/copy.cert" > "$dir/tampered.cert"
if lake env lean --run Main.lean "$dir/tampered.cert" 2>/dev/null; then
    echo "error: a tampered certificate was accepted" >&2
    exit 1
fi
echo "tampered certificate: rejected, as it should be"
