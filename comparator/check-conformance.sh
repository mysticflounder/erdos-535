#!/usr/bin/env bash
# Offline pre-flight for the comparator gate. For each group comparator/<Group>/ it
#   1. builds the group library (the Challenge and Solution modules), and
#   2. runs axiom-audit.lean: every theorem's axioms must be a subset of
#      {propext, Classical.choice, Quot.sound}.
# It does not check that the Challenge and Solution statements agree. The real
# leanprover/comparator run does that; see comparator/README.md.
#
# Usage:
#   comparator/check-conformance.sh             # all groups
#   comparator/check-conformance.sh Headline    # only this group
set -euo pipefail

ALL_GROUPS=(Headline)

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if [[ "$#" -gt 0 ]]; then SELECTED=("$@"); else SELECTED=("${ALL_GROUPS[@]}"); fi

for g in "${SELECTED[@]}"; do
  if [[ ! -d "comparator/$g" ]]; then
    echo "unknown group: $g (there is no directory comparator/$g)" >&2
    exit 2
  fi
done

WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

FAILED=()
TOTAL=0

for g in "${SELECTED[@]}"; do
  AUDIT="comparator/$g/axiom-audit.lean"
  NAMES="$(grep -cE '^#print axioms' "$AUDIT" || true)"
  OUT="$WORK/$g.out"
  fail=0

  echo "== $g: building Challenge / Solution =="
  if ! lake build "$g"; then
    echo "FAIL[$g]: the group library did not build." >&2
    FAILED+=("$g")
    continue
  fi

  echo "== $g: axiom audit ($NAMES theorems) =="
  if ! lake env lean "$AUDIT" >"$OUT" 2>&1; then
    echo "FAIL[$g]: $AUDIT did not compile." >&2
    cat "$OUT" >&2
    FAILED+=("$g")
    continue
  fi
  cat "$OUT"

  # Every axiom named in a report must be permitted. A report can span lines.
  BAD="$(tr '\n' ' ' <"$OUT" | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' \
    | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)"
  if [[ -n "$BAD" ]]; then
    echo "FAIL[$g]: axioms that are not permitted: $BAD" >&2
    fail=1
  fi

  GOT="$(grep -Ec 'depends on axioms|does not depend on any axioms' "$OUT" || true)"
  if [[ "$NAMES" -eq 0 || "$GOT" -ne "$NAMES" ]]; then
    echo "FAIL[$g]: expected $NAMES axiom reports, got $GOT." >&2
    fail=1
  fi

  if [[ "$fail" -ne 0 ]]; then FAILED+=("$g"); continue; fi
  TOTAL=$((TOTAL + NAMES))
  echo "OK[$g]"
done

if [[ "${#FAILED[@]}" -ne 0 ]]; then
  echo "FAIL: ${#FAILED[@]} of ${#SELECTED[@]} groups failed: ${FAILED[*]}" >&2
  exit 1
fi

echo "OK: $TOTAL theorem(s) in ${#SELECTED[@]} group(s) build and use only"
echo "    propext, Classical.choice and Quot.sound."
