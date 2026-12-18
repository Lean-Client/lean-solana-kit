# Getting started with Lean Solana Kit

Build a counter, run four tests in LiteSVM, then check the proof that the compiled program matches its Lean source.
Steps 1–4 run locally. Deployment and verified builds are optional.

| Step | Command | Result |
|---|---|---|
| 1 | `lsk new hello` | Creates a [counter](../templates/program/Program.lean), its proof and a [LiteSVM test](../templates/program/tests/src/main.rs) |
| 2 | `lsk build` | Checks the source with Lake and compiles `build/hello.so` with lean-svm |
| 3 | `lsk test` | Builds and runs the compiled program in LiteSVM |
| 4 | `lsk prove` | Builds, checks the source theorems' axioms and attempts the bytecode proof |
| 5 | `lsk deploy` | Prints deployment commands for devnet by default |
| 6 | `lsk verify PROGRAM_ID` | Prints the steps for a verified build |

## What you need

* CI uses x86-64 Linux. Install Git, curl and a POSIX shell.
* [elan](https://github.com/leanprover/elan) fetches Lean 4.36.0 on the first build, as specified in [`lean-toolchain`](../lean-toolchain).
* `lsk test` uses Rust 1.97.1+ and Cargo from [rustup](https://rustup.rs). The first run compiles LiteSVM.
* `lsk prove` uses Node.js 18 or later.

Start in a directory where `lean-solana-kit/` and `hello/` do not yet exist. Skip the first command if elan is installed.

```sh
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
export LSK_GIT=https://github.com/Lean-Client/lean-solana-kit
git clone --branch v0.2.0 "$LSK_GIT"
export PATH="$HOME/.elan/bin:$PWD/lean-solana-kit/bin:$PATH"
lsk help
```

Keep this shell open for the walkthrough. The release tag matches the dependency in the generated project.
`LSK_GIT` tells the tagged [`lsk`](../bin/lsk) to use the new organization URL in `lakefile.toml`.

## 1. A new project

```sh
lsk new hello && cd hello
```

```
hello/
  lakefile.toml     requires lean-solana-kit at a tagged version (Kit, and the prover for lsk prove)
  lean-toolchain    Lean 4.36.0
  Program.lean      the program and its proof
  tests/            the LiteSVM test (Rust)
```

Open `Program.lean`. Account 0 holds an 8-byte count and belongs to the program. Account 1 must sign.
The instruction carries an unsigned 64-bit amount to add, in little-endian order. The function uses
[Kit's checks and arithmetic](kit.md#blocks).

```lean
@[inline] def add (counter user : AccountView) (progId : Ptr) (amt : UInt64) : SolanaM Unit := do
  requireSigner user
  requireWritable counter
  requireOwner counter progId Err.illegalOwner
  let len ← AccountView.dataLen counter
  SolanaM.require (len == 8) Err.invalidAccountData
  let n ← AccountView.readDataU64 counter 0
  let m ← checkedAdd64 n amt
  AccountView.writeDataU64 counter 0 m
```

The [`add_ok` theorem](../templates/program/Program.lean) assumes the counter's data word fits in memory.
It shows that on success the user signed, the program owns the counter, the count grew by exactly `amt`
without wrapping, and no other byte of memory changed. The proof uses the theorems for each Kit block.

lean-svm compiles a restricted subset of Lean. Follow the template's pattern of `SolanaM` do-blocks with
`@[inline]` helpers over raw memory and no heap. The [reference programs](https://github.com/Lean-Client/lean-amm/tree/main/RefProgs)
offer larger examples. For a [System transfer](../templates/cpi/Program.lean), run `lsk new payment --cpi`
from the parent directory. Continue with the counter in `hello/` for the steps below.

## 2. Build

```sh
lsk build
```

```
✔ [66/68] Built Program
build/hello.so: 1232 bytes, sha256 c2ebdcef…
```

The first build fetches Kit and lean-svm and builds them (about a minute on four cores). Lake checks the
source proofs before `lsk` compiles the program. A failed proof stops the build. Lean allows `sorry` with
a warning, so use `lsk prove` to check the axioms as well.

## 3. Test

```sh
lsk test
```

```
ok   adds 7
ok   refused without the user's signature
ok   refused on overflow
ok   adds up to the maximum
```

The tests run the compiled program in LiteSVM, which uses Agave's runtime code. They cover a successful
addition, a missing signature, overflow and the largest representable result.

## 4. Prove

```sh
lsk prove
```

For the unchanged counter, look for `bytecode: PROVEN`. The command performs two checks.

**Source theorems.** `lsk prove` reads Lean's compiled declarations for `Program` and every module
it imports, directly or indirectly, from the same project build directory. It requires at least one
source theorem and checks private, attributed and nested theorems in any namespace. It prints each
theorem's axiom dependencies and rejects any beyond `propext`, `Classical.choice` and `Quot.sound`,
including `sorryAx`. An explicit project axiom fails even when unused. To include a separate proof
file, import it from `Program`. The check follows dependencies into external packages without requiring
unrelated theorems in those packages to pass.

**Runtime layout.** For a program that reads instruction data after `mulDiv64`, try
`lsk prove --laid-out`. This explicitly requests `RefinesOn InputLaidOut` for a non-CPI program.
The [layout assumption](../Spec/Layout.lean) lets the prover separate input reads from compiler
stack writes. The usual `lsk prove` still requests `Refines` for these programs. CPI programs
continue to require both assumptions described below.

**Bytecode.** `lsk` turns `build/hello.so` into a Lean definition in `Proof/Built/hello.lean`.
The kernel checks the decoded instruction words and the generated theorem in `Proof/hello.lean`.
This is an abbreviated example.

```lean
theorem hello_refines : Refines Built.hello Program.entrypoint := by
  refine_auto hello Program [hello_loop_24] [5 => 14, 15 => 23, …]
```

[`Refines`](../Spec/Refine.lean) compares the exit code and input region (accounts and instruction data).
On each input where the compiled program finishes, the source exits with the same code and leaves the same bytes.
The `refine_auto` tactic steps through the compiled code symbolically using the kit's [sBPF v3 model](../Spec/Sbpf.lean).
Tests compare this model to Agave. Equivalence remains unproven. The model excludes compute metering and memory faults.

### What the prover covers

* Both templates have automatic proofs. The prover handles account checks, arithmetic, account data reads and
  writes, lean-svm's account walk, multiply-and-divide and zeroing loops. See [`libDefs`](../Spec/Auto.lean)
  for the supported library definitions, including parsers for up to eight strictly checked accounts.
* Most other loops, large programs and some Kit blocks such as `checkedMul64`, `moveLamports` and `copyKey`
  remain outside its scope. If the generated proof fails to build, `lsk prove` prints `bytecode: NOT PROVEN`
  and exits with status 1. The source theorems still hold. Use `lsk test` to check specific inputs and see
  [the coverage table](../Spec/AUTO.md#programs) for examples and limits.
* For the separate [Lean AMM v1 example](https://github.com/Lean-Client/lean-amm/blob/main/AmmSpec/Amm/AmmFinal.lean),
  the authors proved refinement by hand for the listed inputs under three runtime assumptions.
  [Deployed AMM v2](https://proofs.leanclient.app/amm-v2) has separate evidence.

### Calls to other programs

For supported System transfers and SPL token transfers (signed by the authority or by PDA seeds), the proof
uses `RefinesOn (fun env => InputLaidOut env ∧ CpiSeesContents env.cpiHandler) …`. The two assumptions matter.

* [`InputLaidOut`](../Spec/Layout.lean) requires the input layout the runtime produces.
* [`CpiSeesContents`](../Spec/Cpi.lean) assumes the runtime answers a call from its contents and the accounts'
  bytes independently of where the caller placed the structures on the stack. A failed placement check in Agave
  aborts the transaction. For completed runs, this assumption concerns Agave with those checks omitted. It is
  argued from Agave's code and remains unproven. [`Spec/CpiSees.lean`](../Spec/CpiSees.lean) proves the property
  for handlers that answer from what the called program receives, including models of a System transfer and an
  SPL Token transfer. The default lean-svm handler fails this condition.

The theorem compares the build with the source making the same call. It leaves the called program's behavior
unspecified. [Recorded checks](../Spec/AUTO.md#programs) took about 30 seconds and 3.5 GB of memory for the
`--cpi` template and about 5 minutes and 19 GB for a 25-line SPL transfer program.

## 5. Deploy

This optional step needs a build and the [Solana CLI](https://docs.anza.xyz/cli/install) 4.x for sBPF v3.
From `hello/`, preview the commands for devnet.

```sh
lsk deploy
```

`lsk` only prints commands. Review them before running them separately. Start on devnet, keep signing material
out of the repository and record the deployed program ID. The deployer is the upgrade authority.
`lsk deploy mainnet-beta` prints the corresponding mainnet instructions.

## 6. Verify

Replace `PROGRAM_ID` with the deployed address. This prints the [Lean Verify](https://leanclient.app/verify)
commands with a devnet comparison. Without an RPC URL the check defaults to mainnet.

```sh
lsk verify PROGRAM_ID https://api.devnet.solana.com
```

For a local comparison, use Docker and the [Lean Verify image](https://github.com/Lean-Client/lean-Solana-client/tree/main/verify).
From the project root, initialize the build recipe once and compare the rebuilt program with devnet.
For this devnet example, stop after `check`.

```sh
alias lean-verify='docker run --rm -u "$(id -u):$(id -g)" -v "$PWD:/build" ghcr.io/midtermdev/lean-verify:4.36.0'
lean-verify init hello 'lake build && lake exe lean-svm build Program Program.entrypoint -o "$OUT"'
lean-verify check PROGRAM_ID https://api.devnet.solana.com
```

For a mainnet deployment, use `lsk verify PROGRAM_ID` and follow the printed mainnet comparison and
publication steps. Publication requires the source and `verify/` in a public repository, the
[`solana-verify` CLI](https://github.com/solana-foundation/solana-verifiable-build) and the upgrade authority.
After submission, `lean-verify status PROGRAM_ID` checks the verifier's result.

A verified build links the on-chain bytes to the repository build. Its `lake build` step checks the source
theorems in the modules it builds. Run `lsk prove` separately for the bytecode theorem. Neither check
replaces an independent review.

## Versions

Kit releases use Git tags `vX.Y.Z`. `lsk new` records the revision in `lakefile.toml`. To choose a fork or
another revision, set `LSK_GIT` to its URL or absolute path and `LSK_REV` to a tag, branch or commit before
running `lsk new`. In an existing project, edit `lakefile.toml` and run `lake update`.
