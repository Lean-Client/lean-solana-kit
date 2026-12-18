import Airdrop
import SolanaOS.NZ

namespace Airdrop.Spec
open LeanSVM Kit SolanaOS

theorem nz_entry (input : Ptr) : NZ (Airdrop.entrypoint input) := by
  simp only [Airdrop.entrypoint, Input.parseStrict3, Input.parse3, AccountView.requireNonDup, process, init,
    addTicket, claim, ours, sameKey, keyDiff, keyOr, requireSigner, requireWritable, copyKey, moveLamports,
    checkedSub64, checkedAdd64]
  nz_basic

end Airdrop.Spec
