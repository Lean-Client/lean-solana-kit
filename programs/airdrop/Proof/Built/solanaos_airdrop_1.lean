import Proof.Built.solanaos_airdrop_0

/-! solanaos_airdrop: instructions 0 to 119. -/

namespace Spec.Built

@[simp high] theorem solanaos_airdropIs_0 : solanaos_airdropIs.getD 0 .bad = .load 8 2 1 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_1 : solanaos_airdropIs.getD 1 .bad = .jmp true 0xa0 2 (.imm 0x3) 481 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_2 : solanaos_airdropIs.getD 2 .bad = .alu true 0xb0 3 (.reg 1) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_3 : solanaos_airdropIs.getD 3 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_4 : solanaos_airdropIs.getD 4 .bad = .load 1 4 1 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_5 : solanaos_airdropIs.getD 5 .bad = .jmp true 0x10 4 (.imm 0xff) 9 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_6 : solanaos_airdropIs.getD 6 .bad = .alu true 0xb0 4 (.reg 1) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_7 : solanaos_airdropIs.getD 7 .bad = .alu true 0x0 4 (.imm 0x10) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_8 : solanaos_airdropIs.getD 8 .bad = .ja 14 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_9 : solanaos_airdropIs.getD 9 .bad = .load 8 4 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_10 : solanaos_airdropIs.getD 10 .bad = .alu true 0x0 4 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_11 : solanaos_airdropIs.getD 11 .bad = .alu true 0x50 4 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_12 : solanaos_airdropIs.getD 12 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_13 : solanaos_airdropIs.getD 13 .bad = .alu true 0xb0 4 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_14 : solanaos_airdropIs.getD 14 .bad = .load 1 3 4 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_15 : solanaos_airdropIs.getD 15 .bad = .jmp true 0x10 3 (.imm 0xff) 19 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_16 : solanaos_airdropIs.getD 16 .bad = .alu true 0xb0 3 (.reg 4) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_17 : solanaos_airdropIs.getD 17 .bad = .alu true 0x0 3 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_18 : solanaos_airdropIs.getD 18 .bad = .ja 23 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_19 : solanaos_airdropIs.getD 19 .bad = .load 8 3 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_20 : solanaos_airdropIs.getD 20 .bad = .alu true 0x0 3 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_21 : solanaos_airdropIs.getD 21 .bad = .alu true 0x50 3 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_22 : solanaos_airdropIs.getD 22 .bad = .alu true 0x0 3 (.reg 4) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_23 : solanaos_airdropIs.getD 23 .bad = .load 1 6 3 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_24 : solanaos_airdropIs.getD 24 .bad = .jmp true 0x10 6 (.imm 0xff) 28 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_25 : solanaos_airdropIs.getD 25 .bad = .alu true 0xb0 6 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_26 : solanaos_airdropIs.getD 26 .bad = .alu true 0x0 6 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_27 : solanaos_airdropIs.getD 27 .bad = .ja 32 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_28 : solanaos_airdropIs.getD 28 .bad = .load 8 6 3 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_29 : solanaos_airdropIs.getD 29 .bad = .alu true 0x0 6 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_30 : solanaos_airdropIs.getD 30 .bad = .alu true 0x50 6 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_31 : solanaos_airdropIs.getD 31 .bad = .alu true 0x0 6 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_32 : solanaos_airdropIs.getD 32 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffffd) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_33 : solanaos_airdropIs.getD 33 .bad = .jmp true 0x10 2 (.imm 0x0) 46 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_34 : solanaos_airdropIs.getD 34 .bad = .load 1 7 6 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_35 : solanaos_airdropIs.getD 35 .bad = .jmp true 0x10 7 (.imm 0xff) 39 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_36 : solanaos_airdropIs.getD 36 .bad = .alu true 0xb0 7 (.reg 6) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_37 : solanaos_airdropIs.getD 37 .bad = .alu true 0x0 7 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_38 : solanaos_airdropIs.getD 38 .bad = .ja 43 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_39 : solanaos_airdropIs.getD 39 .bad = .load 8 7 6 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_40 : solanaos_airdropIs.getD 40 .bad = .alu true 0x0 7 (.imm 0x2867) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_41 : solanaos_airdropIs.getD 41 .bad = .alu true 0x50 7 (.imm 0xfffffffffffffff8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_42 : solanaos_airdropIs.getD 42 .bad = .alu true 0x0 7 (.reg 6) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_43 : solanaos_airdropIs.getD 43 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffff) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_44 : solanaos_airdropIs.getD 44 .bad = .alu true 0xb0 6 (.reg 7) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_45 : solanaos_airdropIs.getD 45 .bad = .ja 33 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_46 : solanaos_airdropIs.getD 46 .bad = .load 8 2 6 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_47 : solanaos_airdropIs.getD 47 .bad = .load 1 7 1 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_48 : solanaos_airdropIs.getD 48 .bad = .jmp true 0x10 7 (.imm 0xff) 52 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_49 : solanaos_airdropIs.getD 49 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_50 : solanaos_airdropIs.getD 50 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_51 : solanaos_airdropIs.getD 51 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_52 : solanaos_airdropIs.getD 52 .bad = .load 1 7 4 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_53 : solanaos_airdropIs.getD 53 .bad = .jmp true 0x10 7 (.imm 0xff) 57 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_54 : solanaos_airdropIs.getD 54 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_55 : solanaos_airdropIs.getD 55 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_56 : solanaos_airdropIs.getD 56 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_57 : solanaos_airdropIs.getD 57 .bad = .load 1 7 3 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_58 : solanaos_airdropIs.getD 58 .bad = .jmp true 0x10 7 (.imm 0xff) 62 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_59 : solanaos_airdropIs.getD 59 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_60 : solanaos_airdropIs.getD 60 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_61 : solanaos_airdropIs.getD 61 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_62 : solanaos_airdropIs.getD 62 .bad = .jmp true 0x30 2 (.imm 0x1) 66 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_63 : solanaos_airdropIs.getD 63 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_64 : solanaos_airdropIs.getD 64 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_65 : solanaos_airdropIs.getD 65 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_66 : solanaos_airdropIs.getD 66 .bad = .alu true 0xb0 7 (.reg 6) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_67 : solanaos_airdropIs.getD 67 .bad = .alu true 0x0 7 (.imm 0x8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_68 : solanaos_airdropIs.getD 68 .bad = .alu true 0x0 7 (.reg 2) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_69 : solanaos_airdropIs.getD 69 .bad = .load 1 8 6 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_70 : solanaos_airdropIs.getD 70 .bad = .jmp true 0x10 8 (.imm 0x0) 402 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_71 : solanaos_airdropIs.getD 71 .bad = .jmp true 0x10 8 (.imm 0x1) 254 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_72 : solanaos_airdropIs.getD 72 .bad = .jmp true 0x10 8 (.imm 0x2) 76 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_73 : solanaos_airdropIs.getD 73 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_74 : solanaos_airdropIs.getD 74 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_75 : solanaos_airdropIs.getD 75 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_76 : solanaos_airdropIs.getD 76 .bad = .load 1 8 3 0x1 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_77 : solanaos_airdropIs.getD 77 .bad = .jmp true 0x10 8 (.imm 0x0) 251 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_78 : solanaos_airdropIs.getD 78 .bad = .load 1 8 3 0x2 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_79 : solanaos_airdropIs.getD 79 .bad = .jmp true 0x50 8 (.imm 0x0) 83 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_80 : solanaos_airdropIs.getD 80 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_81 : solanaos_airdropIs.getD 81 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_82 : solanaos_airdropIs.getD 82 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_83 : solanaos_airdropIs.getD 83 .bad = .load 1 8 1 0xa := by decide +kernel
@[simp high] theorem solanaos_airdropIs_84 : solanaos_airdropIs.getD 84 .bad = .jmp true 0x50 8 (.imm 0x0) 88 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_85 : solanaos_airdropIs.getD 85 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_86 : solanaos_airdropIs.getD 86 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_87 : solanaos_airdropIs.getD 87 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_88 : solanaos_airdropIs.getD 88 .bad = .load 1 8 4 0x2 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_89 : solanaos_airdropIs.getD 89 .bad = .jmp true 0x50 8 (.imm 0x0) 93 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_90 : solanaos_airdropIs.getD 90 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_91 : solanaos_airdropIs.getD 91 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_92 : solanaos_airdropIs.getD 92 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_93 : solanaos_airdropIs.getD 93 .bad = .load 8 8 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_94 : solanaos_airdropIs.getD 94 .bad = .load 8 9 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_95 : solanaos_airdropIs.getD 95 .bad = .load 8 0 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_96 : solanaos_airdropIs.getD 96 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_97 : solanaos_airdropIs.getD 97 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_98 : solanaos_airdropIs.getD 98 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_99 : solanaos_airdropIs.getD 99 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_100 : solanaos_airdropIs.getD 100 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_101 : solanaos_airdropIs.getD 101 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_102 : solanaos_airdropIs.getD 102 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_103 : solanaos_airdropIs.getD 103 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_104 : solanaos_airdropIs.getD 104 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_105 : solanaos_airdropIs.getD 105 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_106 : solanaos_airdropIs.getD 106 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_107 : solanaos_airdropIs.getD 107 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_108 : solanaos_airdropIs.getD 108 .bad = .load 8 9 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_109 : solanaos_airdropIs.getD 109 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_110 : solanaos_airdropIs.getD 110 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_111 : solanaos_airdropIs.getD 111 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_112 : solanaos_airdropIs.getD 112 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_113 : solanaos_airdropIs.getD 113 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_114 : solanaos_airdropIs.getD 114 .bad = .load 8 9 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_115 : solanaos_airdropIs.getD 115 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_116 : solanaos_airdropIs.getD 116 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_117 : solanaos_airdropIs.getD 117 .bad = .load 8 8 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_118 : solanaos_airdropIs.getD 118 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_119 : solanaos_airdropIs.getD 119 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel

end Spec.Built
