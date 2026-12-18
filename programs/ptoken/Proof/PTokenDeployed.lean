import Proof.solanaos_ptoken
import SolanaOS.PTokenSpec
import SolanaOS.PTokenNZ

/-!
# The deployed bytes of `build/solanaos_ptoken.so` do exactly what `PToken.Spec.ProcessDone` says

One theorem over every instruction of the exact ELF (sha256 and rebuild instructions in
`programs/README.md`; the instruction words are in `Proof/Built/solanaos_ptoken_0.lean`).

It joins three kernel-checked facts:
* `Spec.Auto.solanaos_ptoken_refines` (refine_auto, `Proof/solanaos_ptoken.lean`): whenever the build's instruction words finish, the
  Lean source exits with the same code and leaves every byte of the input region (the accounts) the same;
* `PToken.Spec.entrypoint_ok`: every successful source run parsed three distinct accounts and did exactly one
  instruction's `…Done`, with the exact final state;
* `PToken.Spec.nz_entry`: the source never fails with code 0, so exit 0 means the source succeeded.

Hypotheses: only `Loaded` (the loader put the build's read-only data at 0 and the stack where lean-svm expects
it). No CPI handler, token-program or system-program assumption: the program calls no other program.
-/

namespace PToken.Deployed

open LeanSVM Spec SolanaOS

theorem bytecode_ok {env env' : SvmState} {fuel : Nat}
    (hl : Loaded Built.solanaos_ptoken env)
    (hrun : run Built.solanaos_ptoken fuel (start Built.solanaos_ptoken env) = some (.exit 0 env')) :
    ∃ s', PToken.entrypoint inputStart env = .ok () s' ∧ (∀ a, a ≥ inputStart → s'.mem a = env'.mem a) ∧
      ∃ a0 a1 a2 ix pid,
        Input.parseStrict3 inputStart Err.invalidAccountData env = .ok (a0, a1, a2, ix, pid) env ∧
        env.mem a0 = ABI.nonDupMarker ∧ env.mem a1 = ABI.nonDupMarker ∧ env.mem a2 = ABI.nonDupMarker ∧
        PToken.Spec.ProcessDone a0 a1 a2 ix pid env s' := by
  obtain ⟨hc, hm⟩ := Spec.Auto.solanaos_ptoken_refines env env' fuel 0 hl hrun
  unfold SolanaM.runEntry at hc hm
  generalize hr : PToken.entrypoint inputStart env = r at hc hm
  cases r with
  | ok u s' =>
    cases u
    exact ⟨s', rfl, hm, PToken.Spec.entrypoint_ok hr⟩
  | err c s' =>
    exact absurd hc (nz_def.mp (PToken.Spec.nz_entry inputStart) env c s' hr)

end PToken.Deployed
