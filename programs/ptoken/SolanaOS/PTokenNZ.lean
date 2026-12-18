import PToken
import SolanaOS.NZ

namespace PToken.Spec
open LeanSVM Kit SolanaOS

theorem nz_entry (input : Ptr) : NZ (PToken.entrypoint input) := by
  simp only [PToken.entrypoint, Input.parseStrict3, Input.parse3, AccountView.requireNonDup, process, initMint,
    initAccount, mintTo, transfer, burn, ours, sameKey, keyDiff, keyOr, requireSigner, requireWritable, copyKey,
    checkedSub64, checkedAdd64]
  nz_basic

end PToken.Spec
