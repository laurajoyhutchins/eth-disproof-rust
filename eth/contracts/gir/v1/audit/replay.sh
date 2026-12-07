#!/usr/bin/env bash
# Exact source replay; no Mathlib dependency for this coefficient gate.
set -euo pipefail
root="$(git rev-parse --show-toplevel)"
audit="$root/eth/contracts/gir/v1/audit"
pin=63700e306694c58d52fe6ce73b240fb2ffc93a15
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean --version | grep -F 'commit 5045d0056413266e57c625dcd7c365b10e377c52'
git cat-file -e "$pin^{commit}"
git archive "$pin" eth/proofs | tar -x -C "$tmp"
python3 "$audit/gir_coeff_audit_v2.py" --seeds 2000 --out "$tmp/results"
cmp "$tmp/results/gir_coeff_receipt_v2.json" "$audit/gir_coeff_receipt_v2.json"
python3 "$audit/generate_lean_replay.py" "$tmp/results/gir_coeff_cases.json" "$tmp/GirCoefficientReplay.lean"
mkdir "$tmp/olean"
export LEAN_PATH="$tmp/olean"
cd "$tmp/eth/proofs"
for mod in QueryStreamFixedBlocks GirRobustRetrieval GirRobustRetrievalTable GirRobustRetrievalPacket GirBinomial GirAdviceBound GirEmbedding GirLinear GirGeographicCount; do
  lean -o "$tmp/olean/$mod.olean" "$mod.lean" > "$tmp/$mod.log" 2>&1 || { cat "$tmp/$mod.log"; exit 1; }
  cat "$tmp/$mod.log"
  if grep -q sorryAx "$tmp/$mod.log"; then exit 1; fi
done
lean "$tmp/GirCoefficientReplay.lean"
echo 'GIR_COEFFICIENT_REPLAY=PASSED'
