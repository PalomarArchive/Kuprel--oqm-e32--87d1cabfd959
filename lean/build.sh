#!/bin/bash
# Build this package with plain lean against a prebuilt Mathlib v4.37.1, without lake: compile every
# module with warnings as errors, print the axioms of the main theorem and of the main steps of its
# proof, and replay every module in Lean's kernel (leanchecker). It stops at the first failure.
# The defaults are paths on the machine where the proof was checked; override LEAN, PKG or EXTRA.
#   LEAN   the lean 4.37.1 binary (leanchecker is taken from the same directory)
#   PKG    a directory whose subdirectories are built lake packages (mathlib, batteries, ...)
#   EXTRA  extra LEAN_PATH entries, each ending in ':'
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-$HOME/.cache/oqm-lean/toolchains/lean-4.37.1-linux/bin/lean}
PKG=${PKG:-$HOME/.cache/oqm-lean/v4.37.1/.lake/packages}
EXTRA=${EXTRA:-}
BIN=$(dirname "$LEAN")
export LEAN_PATH=$PWD/build:${EXTRA}$(ls -d "$PKG"/*/.lake/build/lib/lean | tr '\n' ':')

# All modules, in dependency order.
MODS="E32.Defs E32.TraceNormAux E32.TraceNorm E32.Blocks E32.Schmidt E32.Main Challenge Solution"
for M in $MODS; do
  F=${M//.//}
  mkdir -p "build/$(dirname "$F")"
  if [ "$M" = Challenge ]; then
    # Challenge.lean states the theorem with `sorry` on purpose. Its only allowed message is the
    # warning "declaration uses `sorry`"; any other message fails the build.
    LOG=$(nice -n 19 "$LEAN" -j1 -DautoImplicit=false \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean" 2>&1) || { printf '%s\n' "$LOG"; exit 1; }
    if [ -n "$LOG" ]; then printf '%s\n' "$LOG"; fi
    if printf '%s\n' "$LOG" | grep -v 'warning: declaration uses .sorry.$' | grep -q .; then
      echo "Challenge: unexpected message"
      exit 1
    fi
  else
    nice -n 19 "$LEAN" -j1 -DautoImplicit=false -DwarningAsError=true \
      -o "build/$F.olean" -i "build/$F.ilean" "$F.lean"
  fi
  echo "$M: ok"
done

# The axioms of the compared theorem and of the main steps of its proof, as reached from Solution.
# The check file is written to build/, which is not part of the repository.
THMS="E32.negativityMonogamy E32.negativity_eq_sum_neg_eigenvalues E32.weighted_le
  E32.core_inequality E32.sq_sum_weight_le_traceNorm E32.exists_rot_orthogonal
  E32.negativity_kron_conj E32.exists_effect E32.norm_trace_mul_le E32.exists_svd"
N=0
{
  printf 'import Solution\n\n'
  printf -- '-- The compared theorem has the type of the statement.\n'
  printf 'example : E32.NegativityMonogamy := E32.negativityMonogamy\n\n'
  for T in $THMS; do printf '#print axioms %s\n' "$T"; N=$((N + 1)); done
} > build/Axioms.lean
AX=$(nice -n 19 "$LEAN" -j1 build/Axioms.lean 2>&1) || { printf '%s\n' "$AX"; exit 1; }
printf '%s\n' "$AX"
# Every theorem must be reported, with no axiom other than propext, Classical.choice, Quot.sound.
FLAT=$(printf '%s\n' "$AX" | tr '\n' ' ')
R=$(printf '%s\n' "$FLAT" | grep -oE 'depends on axioms: \[[^]]*\]|does not depend on any axioms' |
  grep -c . || true)
BAD=$(printf '%s\n' "$FLAT" | grep -oE 'depends on axioms: \[[^]]*\]' | sed 's/^[^[]*\[//; s/\]$//' |
  tr ',' '\n' | tr -d ' ' | grep -cvxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ "$R" != "$N" ] || [ "$BAD" != 0 ]; then
  echo "axioms: unexpected report"
  exit 1
fi

# Replay each module in the kernel, one module per run. leanchecker looks for a program named lean
# on the PATH.
for M in $MODS; do
  PATH=$BIN:$PATH nice -n 19 "$BIN/leanchecker" "$M"
  echo "$M: replayed"
done
echo "leanchecker: ok"
