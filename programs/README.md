# Reproduce the SolanaOS programs

This guide covers the claim-ticket Airdrop and the self-contained pToken in PR #3. pToken here is not SPL Token or Token-2022. No Solana RPC, wallet, or deployment is needed.

## Pins

- Program and Kit baseline: `9c2b8c9754b68184665d26ec30e061e022fb1f9b` in the PR's source fork. Each standalone project resolves Kit from `../..` in this checkout.
- Lean: `leanprover/lean4:v4.36.0` (see each project's `lean-toolchain`).
- lean-svm: `0b534f9df7dbb53c39579a1c89f827b26ae20e42` (root `lakefile.toml` and `lake-manifest.json`).
- The reference hashes below were recorded in the source project's build manifest with Kit v0.1.0 (`96513c7ce11d872a48237ca80a9e70ddda6d76a9`) and the same Lean and lean-svm pins. That Kit revision is **not** the PR checkout's Kit; the hash comparison below is what tests whether this checkout reproduces the same ELF.

Use Linux with Git, elan, and `sha256sum`. Start in a clean checkout:

```sh
git clone https://github.com/Solizardking/lean-solana-kit.git
cd lean-solana-kit
git checkout --detach 9c2b8c9754b68184665d26ec30e061e022fb1f9b
```

## Airdrop

Run from the checkout root:

```sh
(
  set -eu
  cd programs/airdrop
  lean --version
  lake build Airdrop SolanaOS.AirdropSpec SolanaOS.AirdropNZ
  mkdir -p build
  lake exe lean-svm build Airdrop Airdrop.entrypoint -o build/solanaos_airdrop.so
  printf '%s  %s\n' f9582972e31c12d327a5b594e82a478bceb5adc8f88d0aadf7f1256da19d409d build/solanaos_airdrop.so | sha256sum -c -
)
```

Expected: 4,208 bytes. After the hash matches, replay the full proof separately with `(cd programs/airdrop && lake build Proof.AirdropDeployed)`. The target is `Airdrop.Deployed.bytecode_ok`.

## pToken

Run from the checkout root:

```sh
(
  set -eu
  cd programs/ptoken
  lean --version
  lake build PToken SolanaOS.PTokenSpec SolanaOS.PTokenNZ
  mkdir -p build
  lake exe lean-svm build PToken PToken.entrypoint -o build/solanaos_ptoken.so
  printf '%s  %s\n' 36a21be7e2be37e7aa536006202aa3d0e31042d6672a2ad61348a0e5a35f4b0b build/solanaos_ptoken.so | sha256sum -c -
)
```

Expected: 7,224 bytes. After the hash matches, replay the full proof separately with `(cd programs/ptoken && lake build Proof.PTokenDeployed)`. The target is `PToken.Deployed.bytecode_ok`.

## Report the checks separately

A matching ELF hash establishes byte-for-byte reproducibility, not that the theorem checked. Source-level builds check the specification and nonzero-exit lemmas, not the full bytecode refinement. The full proof targets use the committed instruction-word fixtures in `Proof/Built/`; review must also confirm those fixtures describe the rebuilt ELF. Allow substantial memory and time, and report out-of-memory, skipped, and failed checks separately. This guide records reference hashes and replay commands, not a completed independent replay of these PR builds or proofs.

Cross-program properties, such as the shared conservation lemmas, are not included in the standalone projects.
