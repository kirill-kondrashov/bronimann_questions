#!/bin/bash
set -euo pipefail

BIN=".lake/build/bin/check_axioms"

THEOREMS=(
  "BronnimannQuestion3.positive_answer_of_witness"
  "BronnimannQuestion3.positive_answer"
  "BronnimannQuestion1.positive_answer_of_witness"
  "BronnimannQuestion1.positive_answer"
  "GuptaFabrykowski.positive_answer'"
)

run_decl() {
  local decl="$1"
  set +e
  "$BIN" --single "$decl"
  local code=$?
  set -e
  case "$code" in
    0) return 0 ;;
    1) all_ok=0; return 0 ;;
    2) any_temporary=1; return 0 ;;
    *)
      echo "Unexpected exit code $code while checking '$decl'." >&2
      exit "$code"
      ;;
  esac
}

lake build Groups check_axioms >/dev/null

all_ok=1
any_temporary=0

for decl in "${THEOREMS[@]}"; do
  run_decl "$decl"
done

if [ "$all_ok" -eq 1 ]; then
  if [ "$any_temporary" -eq 1 ]; then
    echo "✅ All checked items are free of 'sorry'. Temporary axiom debt (Theorem 4 upper/lower bounds) is explicitly allowed."
  else
    echo "✅ All checked solutions are free of 'sorry' and use only base axioms."
  fi
  exit 0
else
  echo "❌ Base-axiom verification failed."
  exit 1
fi
