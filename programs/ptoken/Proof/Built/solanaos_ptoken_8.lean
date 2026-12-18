import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 840 to 860. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_840 : solanaos_ptokenIs.getD 840 .bad = .load 1 2 6 0x9 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_841 : solanaos_ptokenIs.getD 841 .bad = .load 8 3 4 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_842 : solanaos_ptokenIs.getD 842 .bad = .load 8 6 4 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_843 : solanaos_ptokenIs.getD 843 .bad = .load 8 7 4 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_844 : solanaos_ptokenIs.getD 844 .bad = .load 8 4 4 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_845 : solanaos_ptokenIs.getD 845 .bad = .store 8 1 (.reg 3) 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_846 : solanaos_ptokenIs.getD 846 .bad = .store 8 1 (.reg 6) 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_847 : solanaos_ptokenIs.getD 847 .bad = .store 8 1 (.reg 7) 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_848 : solanaos_ptokenIs.getD 848 .bad = .store 8 1 (.reg 4) 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_849 : solanaos_ptokenIs.getD 849 .bad = .store 8 1 (.imm 0x0) 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_850 : solanaos_ptokenIs.getD 850 .bad = .store 8 1 (.reg 2) 0x88 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_851 : solanaos_ptokenIs.getD 851 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_852 : solanaos_ptokenIs.getD 852 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_853 : solanaos_ptokenIs.getD 853 .bad = .lddw 0 0x1200000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_854 : solanaos_ptokenIs.getD 854 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_855 : solanaos_ptokenIs.getD 855 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_856 : solanaos_ptokenIs.getD 856 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_857 : solanaos_ptokenIs.getD 857 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_858 : solanaos_ptokenIs.getD 858 .bad = .lddw 0 0xb00000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_859 : solanaos_ptokenIs.getD 859 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_860 : solanaos_ptokenIs.getD 860 .bad = .exit := by decide +kernel

end Spec.Built
