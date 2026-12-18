import Proof.Built.solanaos_airdrop_0

/-! solanaos_airdrop: instructions 480 to 483. -/

namespace Spec.Built

@[simp high] theorem solanaos_airdropIs_480 : solanaos_airdropIs.getD 480 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_481 : solanaos_airdropIs.getD 481 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_482 : solanaos_airdropIs.getD 482 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_483 : solanaos_airdropIs.getD 483 .bad = .exit := by decide +kernel

end Spec.Built
