#!/usr/bin/env bash
# Strict, bounded Lean command with process-level diagnostics.
# Usage: bash integration/run_monitored_lean.sh 25m reports/name lean ...
set -euo pipefail
limit=$1
stem=$2
shift 2
mkdir -p "$(dirname "$stem")"
(
  while true; do
    date -u
    ps -eo pid,ppid,stat,etime,time,pcpu,rss,wchan:24,comm | awk '$NF ~ /^(lean|lake|timeout)$/'
    free -m
    sleep 30
  done
) > "$stem-resources.log" 2>&1 &
monitor=$!
cleanup() {
  kill "$monitor" 2>/dev/null || true
  wait "$monitor" 2>/dev/null || true
  tail -n 12 "$stem-resources.log" || true
}
trap cleanup EXIT
/usr/bin/time -v timeout --signal=TERM --kill-after=30s "$limit" lake env "$@" 2>&1 | tee "$stem-axioms.log"
