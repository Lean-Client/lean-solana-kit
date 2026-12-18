#!/bin/sh
# Exercise the same Lean check as lsk prove, without building bytecode.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
check="$root/scripts/CheckAxioms.lean"
mkdir -p "$root/build"
cd "$(mktemp -d "$root/build/axioms.XXXXXX")"
mkdir -p Program project/Program dependency
export LEAN_PATH="$PWD/project:$PWD/dependency"

# An unrelated declaration in a package should not count against the project.
echo 'axiom External.extra : True' > External.lean
lean -o dependency/External.olean External.lean
echo 'import External' > Program/Extra.lean
echo 'import Program.Extra' > Program.lean

check_source() {
  lean -o project/Program/Extra.olean Program/Extra.lean || exit 1
  lean -o project/Program.olean Program.lean || exit 1
  lean "$check" > result 2>&1
}
expect_failure() {
  if check_source; then
    echo 'expected source check to fail' >&2
    exit 1
  fi
  grep -F "$1" result || { cat result; exit 1; }
}

expect_failure 'no project theorem'
echo 'private theorem Other.valid : True := trivial' >> Program/Extra.lean
check_source
grep -F 'Other.valid' result

echo 'theorem Program.clean : True := trivial' >> Program.lean
check_source
grep -F "'Program.clean' depends on axioms: []" result > clean
echo '  @[simp] theorem Other.pending : False := sorry' >> Program/Extra.lean
expect_failure "'Other.pending' depends on unsupported axiom 'sorryAx'"
grep -Fxf clean result

echo 'axiom Other.unused : False' > Program/Extra.lean
expect_failure "'Other.unused' depends on unsupported axiom 'Other.unused'"
echo 'import External
private theorem Other.usesExtra : True := External.extra' > Program/Extra.lean
expect_failure "Other.usesExtra' depends on unsupported axiom 'External.extra'"
