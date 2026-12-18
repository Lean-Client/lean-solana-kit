import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 0 to 119. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_0 : solanaos_ptokenIs.getD 0 .bad = .load 8 2 1 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_1 : solanaos_ptokenIs.getD 1 .bad = .jmp true 0xa0 2 (.imm 0x3) 858 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_2 : solanaos_ptokenIs.getD 2 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_3 : solanaos_ptokenIs.getD 3 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_4 : solanaos_ptokenIs.getD 4 .bad = .load 1 4 1 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_5 : solanaos_ptokenIs.getD 5 .bad = .jmp true 0x10 4 (.imm 0xff) 9 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_6 : solanaos_ptokenIs.getD 6 .bad = .alu true 0xb0 4 (.reg 1) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_7 : solanaos_ptokenIs.getD 7 .bad = .alu true 0x0 4 (.imm 0x10) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_8 : solanaos_ptokenIs.getD 8 .bad = .ja 14 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_9 : solanaos_ptokenIs.getD 9 .bad = .load 8 4 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_10 : solanaos_ptokenIs.getD 10 .bad = .alu true 0x0 4 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_11 : solanaos_ptokenIs.getD 11 .bad = .alu true 0x50 4 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_12 : solanaos_ptokenIs.getD 12 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_13 : solanaos_ptokenIs.getD 13 .bad = .alu true 0xb0 4 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_14 : solanaos_ptokenIs.getD 14 .bad = .load 1 3 4 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_15 : solanaos_ptokenIs.getD 15 .bad = .jmp true 0x10 3 (.imm 0xff) 19 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_16 : solanaos_ptokenIs.getD 16 .bad = .alu true 0xb0 3 (.reg 4) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_17 : solanaos_ptokenIs.getD 17 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_18 : solanaos_ptokenIs.getD 18 .bad = .ja 23 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_19 : solanaos_ptokenIs.getD 19 .bad = .load 8 3 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_20 : solanaos_ptokenIs.getD 20 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_21 : solanaos_ptokenIs.getD 21 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_22 : solanaos_ptokenIs.getD 22 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_23 : solanaos_ptokenIs.getD 23 .bad = .load 1 6 3 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_24 : solanaos_ptokenIs.getD 24 .bad = .jmp true 0x10 6 (.imm 0xff) 28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_25 : solanaos_ptokenIs.getD 25 .bad = .alu true 0xb0 6 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_26 : solanaos_ptokenIs.getD 26 .bad = .alu true 0x0 6 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_27 : solanaos_ptokenIs.getD 27 .bad = .ja 32 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_28 : solanaos_ptokenIs.getD 28 .bad = .load 8 6 3 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_29 : solanaos_ptokenIs.getD 29 .bad = .alu true 0x0 6 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_30 : solanaos_ptokenIs.getD 30 .bad = .alu true 0x50 6 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_31 : solanaos_ptokenIs.getD 31 .bad = .alu true 0x0 6 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_32 : solanaos_ptokenIs.getD 32 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffffd) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_33 : solanaos_ptokenIs.getD 33 .bad = .jmp true 0x10 2 (.imm 0x0) 46 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_34 : solanaos_ptokenIs.getD 34 .bad = .load 1 7 6 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_35 : solanaos_ptokenIs.getD 35 .bad = .jmp true 0x10 7 (.imm 0xff) 39 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_36 : solanaos_ptokenIs.getD 36 .bad = .alu true 0xb0 7 (.reg 6) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_37 : solanaos_ptokenIs.getD 37 .bad = .alu true 0x0 7 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_38 : solanaos_ptokenIs.getD 38 .bad = .ja 43 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_39 : solanaos_ptokenIs.getD 39 .bad = .load 8 7 6 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_40 : solanaos_ptokenIs.getD 40 .bad = .alu true 0x0 7 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_41 : solanaos_ptokenIs.getD 41 .bad = .alu true 0x50 7 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_42 : solanaos_ptokenIs.getD 42 .bad = .alu true 0x0 7 (.reg 6) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_43 : solanaos_ptokenIs.getD 43 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_44 : solanaos_ptokenIs.getD 44 .bad = .alu true 0xb0 6 (.reg 7) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_45 : solanaos_ptokenIs.getD 45 .bad = .ja 33 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_46 : solanaos_ptokenIs.getD 46 .bad = .load 8 2 6 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_47 : solanaos_ptokenIs.getD 47 .bad = .load 1 7 1 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_48 : solanaos_ptokenIs.getD 48 .bad = .jmp true 0x10 7 (.imm 0xff) 52 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_49 : solanaos_ptokenIs.getD 49 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_50 : solanaos_ptokenIs.getD 50 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_51 : solanaos_ptokenIs.getD 51 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_52 : solanaos_ptokenIs.getD 52 .bad = .load 1 7 4 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_53 : solanaos_ptokenIs.getD 53 .bad = .jmp true 0x10 7 (.imm 0xff) 57 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_54 : solanaos_ptokenIs.getD 54 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_55 : solanaos_ptokenIs.getD 55 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_56 : solanaos_ptokenIs.getD 56 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_57 : solanaos_ptokenIs.getD 57 .bad = .load 1 7 3 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_58 : solanaos_ptokenIs.getD 58 .bad = .jmp true 0x10 7 (.imm 0xff) 62 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_59 : solanaos_ptokenIs.getD 59 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_60 : solanaos_ptokenIs.getD 60 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_61 : solanaos_ptokenIs.getD 61 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_62 : solanaos_ptokenIs.getD 62 .bad = .jmp true 0x30 2 (.imm 0x1) 66 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_63 : solanaos_ptokenIs.getD 63 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_64 : solanaos_ptokenIs.getD 64 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_65 : solanaos_ptokenIs.getD 65 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_66 : solanaos_ptokenIs.getD 66 .bad = .alu true 0xb0 7 (.reg 6) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_67 : solanaos_ptokenIs.getD 67 .bad = .alu true 0x0 7 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_68 : solanaos_ptokenIs.getD 68 .bad = .alu true 0x0 7 (.reg 2) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_69 : solanaos_ptokenIs.getD 69 .bad = .load 1 8 6 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_70 : solanaos_ptokenIs.getD 70 .bad = .jmp true 0x10 8 (.imm 0x0) 784 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_71 : solanaos_ptokenIs.getD 71 .bad = .jmp true 0x10 8 (.imm 0x1) 650 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_72 : solanaos_ptokenIs.getD 72 .bad = .jmp true 0x30 2 (.imm 0x9) 76 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_73 : solanaos_ptokenIs.getD 73 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_74 : solanaos_ptokenIs.getD 74 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_75 : solanaos_ptokenIs.getD 75 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_76 : solanaos_ptokenIs.getD 76 .bad = .load 8 9 6 0x9 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_77 : solanaos_ptokenIs.getD 77 .bad = .jmp true 0x10 8 (.imm 0x2) 461 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_78 : solanaos_ptokenIs.getD 78 .bad = .jmp true 0x10 8 (.imm 0x3) 269 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_79 : solanaos_ptokenIs.getD 79 .bad = .jmp true 0x10 8 (.imm 0x4) 83 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_80 : solanaos_ptokenIs.getD 80 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_81 : solanaos_ptokenIs.getD 81 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_82 : solanaos_ptokenIs.getD 82 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_83 : solanaos_ptokenIs.getD 83 .bad = .load 1 8 3 0x1 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_84 : solanaos_ptokenIs.getD 84 .bad = .jmp true 0x10 8 (.imm 0x0) 781 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_85 : solanaos_ptokenIs.getD 85 .bad = .load 1 8 1 0xa := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_86 : solanaos_ptokenIs.getD 86 .bad = .jmp true 0x50 8 (.imm 0x0) 90 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_87 : solanaos_ptokenIs.getD 87 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_88 : solanaos_ptokenIs.getD 88 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_89 : solanaos_ptokenIs.getD 89 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_90 : solanaos_ptokenIs.getD 90 .bad = .load 1 8 4 0x2 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_91 : solanaos_ptokenIs.getD 91 .bad = .jmp true 0x50 8 (.imm 0x0) 95 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_92 : solanaos_ptokenIs.getD 92 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_93 : solanaos_ptokenIs.getD 93 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_94 : solanaos_ptokenIs.getD 94 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_95 : solanaos_ptokenIs.getD 95 .bad = .load 8 8 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_96 : solanaos_ptokenIs.getD 96 .bad = .load 8 0 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_97 : solanaos_ptokenIs.getD 97 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_98 : solanaos_ptokenIs.getD 98 .bad = .load 8 0 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_99 : solanaos_ptokenIs.getD 99 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_100 : solanaos_ptokenIs.getD 100 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_101 : solanaos_ptokenIs.getD 101 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_102 : solanaos_ptokenIs.getD 102 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_103 : solanaos_ptokenIs.getD 103 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_104 : solanaos_ptokenIs.getD 104 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_105 : solanaos_ptokenIs.getD 105 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_106 : solanaos_ptokenIs.getD 106 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_107 : solanaos_ptokenIs.getD 107 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_108 : solanaos_ptokenIs.getD 108 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_109 : solanaos_ptokenIs.getD 109 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_110 : solanaos_ptokenIs.getD 110 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_111 : solanaos_ptokenIs.getD 111 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_112 : solanaos_ptokenIs.getD 112 .bad = .load 8 0 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_113 : solanaos_ptokenIs.getD 113 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_114 : solanaos_ptokenIs.getD 114 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_115 : solanaos_ptokenIs.getD 115 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_116 : solanaos_ptokenIs.getD 116 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_117 : solanaos_ptokenIs.getD 117 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_118 : solanaos_ptokenIs.getD 118 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_119 : solanaos_ptokenIs.getD 119 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel

end Spec.Built
