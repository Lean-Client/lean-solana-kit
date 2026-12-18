import Proof.Built.solanaos_airdrop_0

/-! solanaos_airdrop: instructions 120 to 239. -/

namespace Spec.Built

@[simp high] theorem solanaos_airdropIs_120 : solanaos_airdropIs.getD 120 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_121 : solanaos_airdropIs.getD 121 .bad = .load 8 8 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_122 : solanaos_airdropIs.getD 122 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_123 : solanaos_airdropIs.getD 123 .bad = .jmp true 0x50 8 (.imm 0x0) 476 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_124 : solanaos_airdropIs.getD 124 .bad = .load 8 8 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_125 : solanaos_airdropIs.getD 125 .bad = .jmp true 0x10 8 (.imm 0x40) 129 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_126 : solanaos_airdropIs.getD 126 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_127 : solanaos_airdropIs.getD 127 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_128 : solanaos_airdropIs.getD 128 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_129 : solanaos_airdropIs.getD 129 .bad = .load 8 8 4 0x28 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_130 : solanaos_airdropIs.getD 130 .bad = .load 8 9 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_131 : solanaos_airdropIs.getD 131 .bad = .load 8 0 4 0x30 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_132 : solanaos_airdropIs.getD 132 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_133 : solanaos_airdropIs.getD 133 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_134 : solanaos_airdropIs.getD 134 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_135 : solanaos_airdropIs.getD 135 .bad = .load 8 0 4 0x38 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_136 : solanaos_airdropIs.getD 136 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_137 : solanaos_airdropIs.getD 137 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_138 : solanaos_airdropIs.getD 138 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_139 : solanaos_airdropIs.getD 139 .bad = .load 8 0 4 0x40 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_140 : solanaos_airdropIs.getD 140 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_141 : solanaos_airdropIs.getD 141 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_142 : solanaos_airdropIs.getD 142 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_143 : solanaos_airdropIs.getD 143 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_144 : solanaos_airdropIs.getD 144 .bad = .load 8 9 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_145 : solanaos_airdropIs.getD 145 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_146 : solanaos_airdropIs.getD 146 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_147 : solanaos_airdropIs.getD 147 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_148 : solanaos_airdropIs.getD 148 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_149 : solanaos_airdropIs.getD 149 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_150 : solanaos_airdropIs.getD 150 .bad = .load 8 9 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_151 : solanaos_airdropIs.getD 151 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_152 : solanaos_airdropIs.getD 152 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_153 : solanaos_airdropIs.getD 153 .bad = .load 8 8 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_154 : solanaos_airdropIs.getD 154 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_155 : solanaos_airdropIs.getD 155 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_156 : solanaos_airdropIs.getD 156 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_157 : solanaos_airdropIs.getD 157 .bad = .load 8 8 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_158 : solanaos_airdropIs.getD 158 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_159 : solanaos_airdropIs.getD 159 .bad = .jmp true 0x50 8 (.imm 0x0) 476 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_160 : solanaos_airdropIs.getD 160 .bad = .load 8 8 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_161 : solanaos_airdropIs.getD 161 .bad = .jmp true 0x10 8 (.imm 0x50) 165 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_162 : solanaos_airdropIs.getD 162 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_163 : solanaos_airdropIs.getD 163 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_164 : solanaos_airdropIs.getD 164 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_165 : solanaos_airdropIs.getD 165 .bad = .load 8 8 4 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_166 : solanaos_airdropIs.getD 166 .bad = .load 8 9 1 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_167 : solanaos_airdropIs.getD 167 .bad = .load 8 0 4 0x60 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_168 : solanaos_airdropIs.getD 168 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_169 : solanaos_airdropIs.getD 169 .bad = .load 8 0 1 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_170 : solanaos_airdropIs.getD 170 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_171 : solanaos_airdropIs.getD 171 .bad = .load 8 0 4 0x68 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_172 : solanaos_airdropIs.getD 172 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_173 : solanaos_airdropIs.getD 173 .bad = .load 8 0 1 0x20 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_174 : solanaos_airdropIs.getD 174 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_175 : solanaos_airdropIs.getD 175 .bad = .load 8 0 4 0x70 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_176 : solanaos_airdropIs.getD 176 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_177 : solanaos_airdropIs.getD 177 .bad = .load 8 0 1 0x28 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_178 : solanaos_airdropIs.getD 178 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_179 : solanaos_airdropIs.getD 179 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_180 : solanaos_airdropIs.getD 180 .bad = .load 8 9 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_181 : solanaos_airdropIs.getD 181 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_182 : solanaos_airdropIs.getD 182 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_183 : solanaos_airdropIs.getD 183 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_184 : solanaos_airdropIs.getD 184 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_185 : solanaos_airdropIs.getD 185 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_186 : solanaos_airdropIs.getD 186 .bad = .load 8 9 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_187 : solanaos_airdropIs.getD 187 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_188 : solanaos_airdropIs.getD 188 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_189 : solanaos_airdropIs.getD 189 .bad = .load 8 8 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_190 : solanaos_airdropIs.getD 190 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_191 : solanaos_airdropIs.getD 191 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_192 : solanaos_airdropIs.getD 192 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_193 : solanaos_airdropIs.getD 193 .bad = .load 8 8 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_194 : solanaos_airdropIs.getD 194 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_195 : solanaos_airdropIs.getD 195 .bad = .jmp true 0x10 8 (.imm 0x0) 199 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_196 : solanaos_airdropIs.getD 196 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_197 : solanaos_airdropIs.getD 197 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_198 : solanaos_airdropIs.getD 198 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_199 : solanaos_airdropIs.getD 199 .bad = .load 8 8 4 0x78 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_200 : solanaos_airdropIs.getD 200 .bad = .load 8 9 3 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_201 : solanaos_airdropIs.getD 201 .bad = .load 8 0 4 0x80 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_202 : solanaos_airdropIs.getD 202 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_203 : solanaos_airdropIs.getD 203 .bad = .load 8 0 3 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_204 : solanaos_airdropIs.getD 204 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_205 : solanaos_airdropIs.getD 205 .bad = .load 8 0 4 0x88 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_206 : solanaos_airdropIs.getD 206 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_207 : solanaos_airdropIs.getD 207 .bad = .load 8 0 3 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_208 : solanaos_airdropIs.getD 208 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_209 : solanaos_airdropIs.getD 209 .bad = .load 8 0 4 0x90 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_210 : solanaos_airdropIs.getD 210 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_211 : solanaos_airdropIs.getD 211 .bad = .load 8 0 3 0x20 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_212 : solanaos_airdropIs.getD 212 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_213 : solanaos_airdropIs.getD 213 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_214 : solanaos_airdropIs.getD 214 .bad = .load 8 9 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_215 : solanaos_airdropIs.getD 215 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_216 : solanaos_airdropIs.getD 216 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_217 : solanaos_airdropIs.getD 217 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_218 : solanaos_airdropIs.getD 218 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_219 : solanaos_airdropIs.getD 219 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_220 : solanaos_airdropIs.getD 220 .bad = .load 8 9 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_221 : solanaos_airdropIs.getD 221 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_222 : solanaos_airdropIs.getD 222 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_223 : solanaos_airdropIs.getD 223 .bad = .load 8 8 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_224 : solanaos_airdropIs.getD 224 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_225 : solanaos_airdropIs.getD 225 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_226 : solanaos_airdropIs.getD 226 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_227 : solanaos_airdropIs.getD 227 .bad = .load 8 8 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_228 : solanaos_airdropIs.getD 228 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_229 : solanaos_airdropIs.getD 229 .bad = .jmp true 0x50 8 (.imm 0x0) 476 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_230 : solanaos_airdropIs.getD 230 .bad = .load 8 8 4 0xa0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_231 : solanaos_airdropIs.getD 231 .bad = .jmp true 0x50 8 (.imm 0x0) 455 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_232 : solanaos_airdropIs.getD 232 .bad = .load 8 8 4 0x98 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_233 : solanaos_airdropIs.getD 233 .bad = .load 8 9 1 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_234 : solanaos_airdropIs.getD 234 .bad = .jmp true 0x20 8 (.reg 9) 248 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_235 : solanaos_airdropIs.getD 235 .bad = .load 8 0 3 0x48 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_236 : solanaos_airdropIs.getD 236 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_237 : solanaos_airdropIs.getD 237 .bad = .alu true 0x10 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_238 : solanaos_airdropIs.getD 238 .bad = .alu true 0x0 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_239 : solanaos_airdropIs.getD 239 .bad = .jmp true 0xb0 0 (.reg 8) 243 := by decide +kernel

end Spec.Built
