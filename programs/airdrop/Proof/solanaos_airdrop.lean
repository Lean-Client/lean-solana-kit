import Spec.Auto
import Proof.Built.solanaos_airdrop
import Airdrop

/-! solanaos_airdrop: the build refines its Lean source, proven by `refine_auto` (scripts/proof-gen.mjs). -/

namespace Spec.Auto
open LeanSVM

theorem solanaos_airdrop_loop_33 : SkipLoopAt Built.solanaos_airdropIs 33 46 2 7 6 := by simp [SkipLoopAt]

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem solanaos_airdrop_refines : Refines Built.solanaos_airdrop Airdrop.entrypoint := by
  refine_auto solanaos_airdrop Airdrop [solanaos_airdrop_loop_33]
    [5 => 14, 15 => 23, 24 => 32, 35 => 43]

end Spec.Auto
