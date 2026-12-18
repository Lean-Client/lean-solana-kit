# NativePoolCanary

A standalone Lean Solana Kit example that inspects four synthetic accounts: a pool, a position, a holder and a vault. The only supported operation checks the fixture layout, relationships, signatures and balances. It performs no CPI, account writes, custody action, or deployment. The fixture uses a synthetic token owner; acceptance does not authenticate a real token account.

## What is proved

`Observation.lean` is a pure model of the final arithmetic guards. Lean checks six theorems: accepted observations cover the active claim and SOL reserve, insufficient vault tokens or pool lamports are rejected, and overflowing token or native SOL backing is rejected. The model does not prove parsing, account nonmutation, or source-to-sBPF refinement. The separate LiteSVM test exercises the compiled ELF with read-only account metas and asserts each expected instruction-level rejection (not an unrelated transaction failure). It compares the inspected accounts before and after each observation.

## Reproduce

Use Linux x86-64, Lean 4.36.0, Git, a C toolchain and sha256sum. The Lake manifest pins lean-svm; the Kit comes from the same checkout. For the offline LiteSVM test, install Rust 1.100.1.

```sh
cd programs/native-pool-canary
sh check.sh
```

The script checks the Lean proofs and their axioms, compares two compiler outputs against each other and the expected SHA-256 (3,328 bytes), then runs the locked LiteSVM test. No RPC, wallet, or deployed program is needed.

## Provenance

`NativePoolCanary.lean` and the LiteSVM fixture are from SolanaOS Lean programs, source revision `644d1643c58297b98fdb477f0175752907bec02c`, copyright 2026 Solizardking (Apache-2.0, see NOTICE). The arithmetic model and standalone packaging are part of this example.
