#!/bin/sh
# Compile the given sieve parts one after another, logging the wall time of each.
# Usage: sh scripts/run_parts.sh 00 02 04 ...
cd "$(dirname "$0")/.." || exit 1
mkdir -p .lake/build/lib/lean/GeneralizedBeal logs
for j in "$@"; do
  start=$(date +%s)
  if lake env lean -o ".lake/build/lib/lean/GeneralizedBeal/Sieve235Part$j.olean" \
      "GeneralizedBeal/Sieve235Part$j.lean" > "logs/part$j.log" 2>&1; then
    status=ok
  else
    status=FAILED
  fi
  echo "part $j $status $(( $(date +%s) - start )) s" | tee -a logs/parts_summary.txt
done
