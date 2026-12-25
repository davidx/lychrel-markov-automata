#!/usr/bin/env bash
# ==============================================================================
# Turnkey Cloud CPU Runner for Lychrel Markov-Automata Phase-2 Sweeps
# ==============================================================================
# Zero external library dependencies (requires only C++20 g++/clang++ & python3):
#   Ubuntu / Debian:      sudo apt-get update && sudo apt-get install -y build-essential python3 tmux
#   Amazon Linux / RHEL:  sudo dnf install -y gcc-c++ make python3 tmux
#
# Usage:
#   ./scripts/run_cloud_sweeps.sh                 # builds, verifies, runs bases<=50000 + p1=11 + p1=12 + stage2
#   ./scripts/run_cloud_sweeps.sh p11 0/4         # runs shard 0 of 4 for Base-10 p1=11
#   ./scripts/run_cloud_sweeps.sh p12 0/4         # runs shard 0 of 4 for Base-10 p1=12
#   ./scripts/run_cloud_sweeps.sh stage2 LOGFILE  # deep high-RAM Stage-2 resolution on [OPEN SIG] lines
#   ./scripts/run_cloud_sweeps.sh bases 50000     # sweeps b = 24t + 2 up to 50,000
#   ./scripts/run_cloud_sweeps.sh outer-k5        # verifies G_5(10) (9e9 states, 1.12 GB bitset)
# ==============================================================================

set -euo pipefail

cd "$(dirname "$0")/.."
mkdir -p results

echo "[1/3] Compiling C++20 solvers with native CPU optimizations..."
make all

echo "[2/3] Running formal certificate verifier..."
python3 verify_certificates.py

MODE="${1:-all}"
ARG2="${2:-}"
TS="$(date -u +%Y%m%dT%H%M%SZ)"

echo "[3/3] Launching cloud compute mode: ${MODE} (timestamp ${TS})"

run_stage2_if_open() {
  local logfile="$1"
  local openfile="${logfile%.log}_open.txt"
  grep '\[OPEN SIG\]' "${logfile}" > "${openfile}" || true
  local n_open
  n_open="$(wc -l < "${openfile}" | tr -d ' ')"
  if [[ "${n_open}" -gt 0 ]]; then
    echo ">>> Found ${n_open} Stage-1 open signatures -> launching Factored Prefix-Suffix Stage-2 resolution..."
    ./bin/factored_stage3 --sig-file "${openfile}" --base 10 | tee "${logfile%.log}_factored.log"
  else
    echo ">>> Zero open signatures in ${logfile} (Stage-2 not needed!)."
  fi
}

case "${MODE}" in
  p11)
    SHARD="${ARG2:-0/1}"
    LOG="results/base10_p11_shard_${SHARD/\//of}_${TS}.log"
    ./bin/base10_p8_p9_sweep --p1 11 --shard "${SHARD}" --outer-arena 1500000 --center-arena 4000000 | tee "${LOG}"
    run_stage2_if_open "${LOG}"
    ;;
  p12)
    SHARD="${ARG2:-0/1}"
    LOG="results/base10_p12_shard_${SHARD/\//of}_${TS}.log"
    ./bin/base10_p8_p9_sweep --p1 12 --shard "${SHARD}" --outer-arena 1500000 --center-arena 4000000 | tee "${LOG}"
    run_stage2_if_open "${LOG}"
    ;;
  stage2)
    if [[ -z "${ARG2}" || ! -f "${ARG2}" ]]; then
      echo "Usage: $0 stage2 <path-to-log-or-open-sigs-file>" >&2
      exit 1
    fi
    run_stage2_if_open "${ARG2}"
    ;;
  bases)
    MAXB="${ARG2:-50000}"
    ./bin/p2_family_sweep --min-base 2 --max-base "${MAXB}" --outer-depth 2500 --center-depth 1500 \
      --outer-arena 2000000 --center-arena 2000000 --print-certs | tee "results/p2_family_b${MAXB}_${TS}.log"
    ;;
  outer-k5)
    ./bin/outer_shell --only-b10-k5 | tee "results/outer_shell_b10_k5_${TS}.log"
    ;;
  all)
    ./bin/outer_shell --only-b10-k5 | tee "results/outer_shell_b10_k5_${TS}.log"
    ./bin/p2_family_sweep --min-base 2 --max-base 50000 --outer-depth 2500 --center-depth 1500 \
      --outer-arena 2500000 --center-arena 2500000 --print-certs | tee "results/p2_family_b50000_${TS}.log"
    LOG11="results/base10_p11_${TS}.log"
    ./bin/base10_p8_p9_sweep --p1 11 --outer-arena 300000 --center-arena 1000000 | tee "${LOG11}"
    run_stage2_if_open "${LOG11}"
    LOG12="results/base10_p12_${TS}.log"
    ./bin/base10_p8_p9_sweep --p1 12 --outer-arena 300000 --center-arena 1000000 | tee "${LOG12}"
    run_stage2_if_open "${LOG12}"
    ;;
  *)
    echo "Unknown mode: ${MODE}. Expected one of: all, p11, p12, stage2, bases, outer-k5" >&2
    exit 1
    ;;
esac
