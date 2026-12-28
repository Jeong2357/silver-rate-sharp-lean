#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build +Manuscript
lake env lean Audit.lean | tee statements.log
lake env lean Dependencies.lean > dependencies.log
python3 -B scripts/check.py dependencies.log "$@"
