#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
test "$(git -C .lake/packages/lean-svm rev-parse HEAD)" = 0b534f9df7dbb53c39579a1c89f827b26ae20e42
mkdir -p build
lake env lean Observation.lean > build/axioms.txt
cat build/axioms.txt
for theorem in activeCovered nativeReserveCovered rejectsShortVault rejectsShortLamports rejectsOverflow; do
  grep -Fx "'NativePoolCanary.Observation.$theorem' depends on axioms: [propext, Quot.sound]" build/axioms.txt > /dev/null
done
grep -Fx "'NativePoolCanary.Observation.rejectsNativeOverflow' does not depend on any axioms" build/axioms.txt > /dev/null
test "$(wc -l < build/axioms.txt)" -eq 6
lake exe lean-svm build NativePoolCanary NativePoolCanary.entrypoint -o build/native_pool_canary.so
lake exe lean-svm build NativePoolCanary NativePoolCanary.entrypoint -o build/native_pool_canary-rebuild.so
cmp build/native_pool_canary.so build/native_pool_canary-rebuild.so
sha256sum -c BUILD-HASHES
(
  cd tests
  NATIVE_POOL_CANARY_ELF="$(pwd)/../build/native_pool_canary.so" \
    cargo test --locked --test native_pool_canary -- --nocapture
)
