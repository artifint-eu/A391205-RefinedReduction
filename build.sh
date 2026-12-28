#!/usr/bin/env bash
# Run with lake env bash build.sh from the repository root.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp -- *.lean "$tmp/"
export LEAN_PATH="$tmp:${LEAN_PATH:?use lake env bash build.sh}"
export LEAN_NUM_THREADS=2
lean --version
while read -r hash file; do
  echo "Checking $file"
  (cd "$tmp" && lean -j2 -R . -o "${file%.lean}.olean" "$file" </dev/null)
done < SHA256SUMS | tee "$tmp/output"
grep 'depends on axioms:' "$tmp/output" > "$tmp/axioms"
diff -u AXIOMS.txt "$tmp/axioms"
echo "All proof modules compiled and axiom reports matched."
