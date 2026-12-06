#!/usr/bin/env bash
# Build only original pinned upstream modules. Never compile project candidates here.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
stage="${1:?expected target count or all}"
minutes="${2:?expected stage time limit in minutes}"
[[ "$minutes" =~ ^[1-9][0-9]*$ ]] || exit 2
mapfile -t targets < "$root/eth/proofs/query-independent-targets.txt"
(("${#targets[@]}" > 0))
for target in "${targets[@]}"; do
  [[ "$target" =~ ^OAI\.Algorithms\.SubexponentialSAT\.[A-Za-z0-9_.]+$ ]] || exit 2
done
if [[ "$stage" != all ]]; then
  [[ "$stage" =~ ^[1-9][0-9]*$ ]] || exit 2
  targets=("${targets[@]:0:stage}")
fi
cd "$root/instrumentation/lean-env"
start=$SECONDS
# Terminate the Lake process group BEFORE the GitHub job deadline so that a
# subsequent cache/save step can persist completed, immutable dependency objects.
# No incomplete stage is treated as successful. Lake revalidates on every restore.
set +e
timeout --signal=TERM --kill-after=30s "${minutes}m" lake -K maxJobs=2 build "${targets[@]}"
rc=$?
set -e
printf 'QUERY_UPSTREAM_STAGE=%s TARGETS=%s SECONDS=%s EXIT=%s\n' \
  "$stage" "${#targets[@]}" "$((SECONDS-start))" "$rc" >> "${GITHUB_STEP_SUMMARY:-/dev/null}"
if [[ -d .lake/build ]]; then du -sh .lake/build; fi
exit "$rc"
