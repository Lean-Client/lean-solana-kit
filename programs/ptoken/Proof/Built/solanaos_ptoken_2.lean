import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 120 to 239. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_120 : solanaos_ptokenIs.getD 120 .bad = .load 8 8 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_121 : solanaos_ptokenIs.getD 121 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_122 : solanaos_ptokenIs.getD 122 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_123 : solanaos_ptokenIs.getD 123 .bad = .load 8 0 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_124 : solanaos_ptokenIs.getD 124 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_125 : solanaos_ptokenIs.getD 125 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_126 : solanaos_ptokenIs.getD 126 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_127 : solanaos_ptokenIs.getD 127 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_128 : solanaos_ptokenIs.getD 128 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_129 : solanaos_ptokenIs.getD 129 .bad = .load 8 0 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_130 : solanaos_ptokenIs.getD 130 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_131 : solanaos_ptokenIs.getD 131 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_132 : solanaos_ptokenIs.getD 132 .bad = .load 8 8 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_133 : solanaos_ptokenIs.getD 133 .bad = .jmp true 0x10 8 (.imm 0x30) 137 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_134 : solanaos_ptokenIs.getD 134 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_135 : solanaos_ptokenIs.getD 135 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_136 : solanaos_ptokenIs.getD 136 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_137 : solanaos_ptokenIs.getD 137 .bad = .load 8 8 4 0x28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_138 : solanaos_ptokenIs.getD 138 .bad = .load 8 0 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_139 : solanaos_ptokenIs.getD 139 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_140 : solanaos_ptokenIs.getD 140 .bad = .load 8 0 4 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_141 : solanaos_ptokenIs.getD 141 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_142 : solanaos_ptokenIs.getD 142 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_143 : solanaos_ptokenIs.getD 143 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_144 : solanaos_ptokenIs.getD 144 .bad = .load 8 0 4 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_145 : solanaos_ptokenIs.getD 145 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_146 : solanaos_ptokenIs.getD 146 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_147 : solanaos_ptokenIs.getD 147 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_148 : solanaos_ptokenIs.getD 148 .bad = .load 8 0 4 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_149 : solanaos_ptokenIs.getD 149 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_150 : solanaos_ptokenIs.getD 150 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_151 : solanaos_ptokenIs.getD 151 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_152 : solanaos_ptokenIs.getD 152 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_153 : solanaos_ptokenIs.getD 153 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_154 : solanaos_ptokenIs.getD 154 .bad = .load 8 0 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_155 : solanaos_ptokenIs.getD 155 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_156 : solanaos_ptokenIs.getD 156 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_157 : solanaos_ptokenIs.getD 157 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_158 : solanaos_ptokenIs.getD 158 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_159 : solanaos_ptokenIs.getD 159 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_160 : solanaos_ptokenIs.getD 160 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_161 : solanaos_ptokenIs.getD 161 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_162 : solanaos_ptokenIs.getD 162 .bad = .load 8 8 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_163 : solanaos_ptokenIs.getD 163 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_164 : solanaos_ptokenIs.getD 164 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_165 : solanaos_ptokenIs.getD 165 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_166 : solanaos_ptokenIs.getD 166 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_167 : solanaos_ptokenIs.getD 167 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_168 : solanaos_ptokenIs.getD 168 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_169 : solanaos_ptokenIs.getD 169 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_170 : solanaos_ptokenIs.getD 170 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_171 : solanaos_ptokenIs.getD 171 .bad = .load 8 0 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_172 : solanaos_ptokenIs.getD 172 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_173 : solanaos_ptokenIs.getD 173 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_174 : solanaos_ptokenIs.getD 174 .bad = .load 8 8 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_175 : solanaos_ptokenIs.getD 175 .bad = .jmp true 0x10 8 (.imm 0x48) 179 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_176 : solanaos_ptokenIs.getD 176 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_177 : solanaos_ptokenIs.getD 177 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_178 : solanaos_ptokenIs.getD 178 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_179 : solanaos_ptokenIs.getD 179 .bad = .load 8 8 4 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_180 : solanaos_ptokenIs.getD 180 .bad = .load 8 0 3 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_181 : solanaos_ptokenIs.getD 181 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_182 : solanaos_ptokenIs.getD 182 .bad = .load 8 0 4 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_183 : solanaos_ptokenIs.getD 183 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_184 : solanaos_ptokenIs.getD 184 .bad = .load 8 0 3 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_185 : solanaos_ptokenIs.getD 185 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_186 : solanaos_ptokenIs.getD 186 .bad = .load 8 0 4 0x88 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_187 : solanaos_ptokenIs.getD 187 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_188 : solanaos_ptokenIs.getD 188 .bad = .load 8 0 3 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_189 : solanaos_ptokenIs.getD 189 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_190 : solanaos_ptokenIs.getD 190 .bad = .load 8 0 4 0x90 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_191 : solanaos_ptokenIs.getD 191 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_192 : solanaos_ptokenIs.getD 192 .bad = .load 8 0 3 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_193 : solanaos_ptokenIs.getD 193 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_194 : solanaos_ptokenIs.getD 194 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_195 : solanaos_ptokenIs.getD 195 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_196 : solanaos_ptokenIs.getD 196 .bad = .load 8 0 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_197 : solanaos_ptokenIs.getD 197 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_198 : solanaos_ptokenIs.getD 198 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_199 : solanaos_ptokenIs.getD 199 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_200 : solanaos_ptokenIs.getD 200 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_201 : solanaos_ptokenIs.getD 201 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_202 : solanaos_ptokenIs.getD 202 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_203 : solanaos_ptokenIs.getD 203 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_204 : solanaos_ptokenIs.getD 204 .bad = .load 8 8 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_205 : solanaos_ptokenIs.getD 205 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_206 : solanaos_ptokenIs.getD 206 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_207 : solanaos_ptokenIs.getD 207 .bad = .load 8 0 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_208 : solanaos_ptokenIs.getD 208 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_209 : solanaos_ptokenIs.getD 209 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_210 : solanaos_ptokenIs.getD 210 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_211 : solanaos_ptokenIs.getD 211 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_212 : solanaos_ptokenIs.getD 212 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_213 : solanaos_ptokenIs.getD 213 .bad = .load 8 0 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_214 : solanaos_ptokenIs.getD 214 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_215 : solanaos_ptokenIs.getD 215 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_216 : solanaos_ptokenIs.getD 216 .bad = .load 8 8 4 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_217 : solanaos_ptokenIs.getD 217 .bad = .load 8 0 1 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_218 : solanaos_ptokenIs.getD 218 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_219 : solanaos_ptokenIs.getD 219 .bad = .load 8 0 4 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_220 : solanaos_ptokenIs.getD 220 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_221 : solanaos_ptokenIs.getD 221 .bad = .load 8 0 1 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_222 : solanaos_ptokenIs.getD 222 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_223 : solanaos_ptokenIs.getD 223 .bad = .load 8 0 4 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_224 : solanaos_ptokenIs.getD 224 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_225 : solanaos_ptokenIs.getD 225 .bad = .load 8 0 1 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_226 : solanaos_ptokenIs.getD 226 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_227 : solanaos_ptokenIs.getD 227 .bad = .load 8 0 4 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_228 : solanaos_ptokenIs.getD 228 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_229 : solanaos_ptokenIs.getD 229 .bad = .load 8 0 1 0x28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_230 : solanaos_ptokenIs.getD 230 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_231 : solanaos_ptokenIs.getD 231 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_232 : solanaos_ptokenIs.getD 232 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_233 : solanaos_ptokenIs.getD 233 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_234 : solanaos_ptokenIs.getD 234 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_235 : solanaos_ptokenIs.getD 235 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_236 : solanaos_ptokenIs.getD 236 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_237 : solanaos_ptokenIs.getD 237 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_238 : solanaos_ptokenIs.getD 238 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_239 : solanaos_ptokenIs.getD 239 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel

end Spec.Built
