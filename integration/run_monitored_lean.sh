#!/usr/bin/env bash
# Strict, bounded Lean command with process-level diagnostics.
# Usage: bash integration/run_monitored_lean.sh 25m reports/name lean ...
set -euo pipefail
limit=$1
stem=$2
shift 2
mkdir -p "$(dirname "$stem")"
parent=$$
(
  while true; do
    date -u
    ps -eo pid,ppid,stat,etime,time,pcpu,rss,wchan:24,comm | awk '$NF ~ /^(lean|lake|timeout)$/'
    free -m
    # Stop only this command's timeout process before the hosted runner
    # itself runs out of available RAM and swap, preserving diagnostics.
    read -r avail swap_total swap_free < <(awk '
      /^MemAvailable:/ {a=$2}
      /^SwapTotal:/ {t=$2}
      /^SwapFree:/ {f=$2}
      END {print a+0,t+0,f+0}' /proc/meminfo)
    if (( avail < 1536 * 1024 && (swap_total == 0 || swap_free < 256 * 1024) )); then
      timer=$(pgrep -P "$parent" -x time | head -n1 || true)
      if [[ -n "$timer" ]]; then
        child=$(pgrep -P "$timer" -x timeout | head -n1 || true)
        if [[ -n "$child" ]]; then
          echo "MEMORY GUARD: available=$avail KiB, swap_free=$swap_free KiB; terminating only timeout PID $child"
          kill -TERM "$child" 2>/dev/null || true
          break
        fi
      fi
    fi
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
