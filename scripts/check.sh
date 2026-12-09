#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

SKIP_BUILD=0
if [ "${1:-}" = "--skip-build" ]; then
  SKIP_BUILD=1
elif [ "$#" -gt 0 ]; then
  echo "Usage: $0 [--skip-build]" >&2
  exit 2
fi

echo "=== 1. Static forbidden-pattern scan ==="
if grep -rnE '\b(sorry|native_decide|implemented_by|unsafe)\b' Protop/ Main.lean Examples/; then
  echo "ERROR: Forbidden pattern found in Protop/, Main.lean, or Examples/" >&2
  exit 1
fi
echo "OK: no forbidden patterns in Protop/, Main.lean, or Examples/"

if [ "$SKIP_BUILD" -eq 0 ]; then
  echo "=== 2. Pinned Lean/Lake build ==="
  BUILD_LOG="$(mktemp)"
  trap 'rm -f "$BUILD_LOG"' EXIT
  set -o pipefail
  lake build 2>&1 | tee "$BUILD_LOG"
  if grep -nE 'warning: (Protop/|Main\.lean)' "$BUILD_LOG"; then
    echo "ERROR: Lean warnings detected in Protop/ or Main.lean" >&2
    exit 1
  fi
  echo "OK: clean build with 0 Lean warnings in Protop/ and Main.lean"
else
  echo "=== 2. Skipped lake build (--skip-build) ==="
fi

echo "=== 3. Native VM benchmark (protop) ==="
if [ -x /usr/bin/time ]; then
  /usr/bin/time -f "Benchmark metrics (host observation): wall=%es max_rss=%M KiB" ./.lake/build/bin/protop
else
  ./.lake/build/bin/protop
fi

echo "=== 4. DSL validation & name-resolution tests ==="
lake env lean Tests/DSLTests.lean

echo "=== 5. Track B pure syntactic canonicity tests ==="
lake env lean Tests/CanonicityTests.lean

echo "=== 5b. Uniform representation theorem tests ==="
lake env lean Tests/RepresentationTests.lean

echo "=== 5c. Runnable readbackPointAuto quickstart example ==="
lake env lean --run Examples/ReadbackQuickstart.lean

echo "=== 6. Track A1 pure real algebra, reciprocal & modulus-reindexing tests ==="
lake env lean Tests/RealAlgebraTests.lean

echo "=== 7. Track A2 pure real sqrt, complex numbers & constructive FTA tests ==="
lake env lean Tests/ComplexTests.lean

echo "=== 8. Independent arithmetic probes ==="
lake env lean --run Tests/ArithmeticProbe.lean

echo "=== 9. Track C free-topos bi-initiality tests ==="
lake env lean Tests/FreeToposTests.lean

echo "=== 9b. Isolated Set-model universal-property test (Freeness only) ==="
lake env lean Tests/SetModelIsolationTests.lean

echo "=== 10. Transitive axiom & purity audit ==="
lake env lean Tests/AxiomAudit.lean

echo "ALL CHECKS PASSED."
