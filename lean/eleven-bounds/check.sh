#!/usr/bin/env bash
# Run from the project root as described in VERIFY.md.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
out="$(mktemp -d "${TMPDIR:-/tmp}/eleven-bounds.XXXXXXXX")"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
check() {
  local src="$1" name="$2" log="$out/$2.log"
  printf '\nChecking %s\n' "$name"
  if ! lean -R "$src" -o "$out/$name.olean" "$src/$name.lean" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  cat "$log"
  if grep -Eq '(^|[^[:alnum:]_])(axiom|admit|sorry|sorryAx|unsafe|native_decide)([^[:alnum:]_]|$)' "$src/$name.lean"; then
    echo "Review unchecked constructs in $name.lean" >&2
    exit 1
  fi
  if ! grep -Eq '(depends on axioms:|does not depend on any axioms)' "$log" ||
     grep -Eq '(warning:|error:|sorryAx)' "$log" ||
     grep 'depends on axioms:' "$log" | grep -Ev 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "Review diagnostics or axiom list in $name.lean" >&2
    exit 1
  fi
}
case "${1:-all}" in
  shift|table|all) ;;
  *) echo "Usage: $0 [shift|table|all]" >&2; exit 2 ;;
esac
check "$here/.." ShortProducts
for name in DCost DLink DComponent DWindow DSlots DResponse DBalance DSupport DAccount DNeed DEdge UQuad UPlaces UGather UExact UBridge
do
  check "$here" "$name"
done
if [[ ${1:-all} == shift ]]; then exit 0; fi
for name in ElevenProducts TightImages ExactShortProducts TightTables MixedSlots HyperplaneLift FiveSeven
do
  check "$here/.." "$name"
done
for name in EBase EPlane ECommon EProbe ERows EThin ERecip EJoint EClash ECopies EMaximum EReplace EEnds ESpecial EEdge EStrip ETwo EDual EFour TThree DTernary SBit SFeed SDense SParity SCheck SWords SOutput SHit SCut SBridge Table
do
  check "$here" "$name"
done
if [[ ${1:-all} == table ]]; then exit 0; fi
# Lemmas for the finite searches and 878 supplemental square restrictions.
for name in SPlanes SCase00 SCase01 SCase02 SCase03 SCase04 SCase05 SCase06 SCase07 SCase08 SCase09 SCase10 SCase11 SCase12 SCase13 SCase14 SCase15 SCase16 SCase17 SCase18 SCase19 SCase20 SCase21 SCase22 SCase23 SCase24 SCase25 SCase26 SCase27 SCases ProductFlats ProductSums
do
  check "$here" "$name"
done
# The three original specialized endings from v0.1.0.
for name in EBands EColumns EReadout EInner EResidual EQuadratic TPoly TGrowth TExpand TLines TBasis TTransfer TLarge TLimit TTest TSeparate TTwo TIndex TLinear TQuot TAlternative DDimension DTriple DPairs DSplit DBasis DShift DFormula DRelations DRows DCubic DFull DExpand DGroups DCommute DComplement DAlternative
do
  check "$here" "$name"
done
for file in "$here"/*.lean; do
  [ -f "$out/$(basename "$file" .lean).olean" ] || { echo "Module omitted from check $file" >&2; exit 1; }
done
