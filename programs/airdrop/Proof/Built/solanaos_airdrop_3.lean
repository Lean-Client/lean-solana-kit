import Proof.Built.solanaos_airdrop_0

/-! solanaos_airdrop: instructions 240 to 359. -/

namespace Spec.Built

@[simp high] theorem solanaos_airdropIs_240 : solanaos_airdropIs.getD 240 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_241 : solanaos_airdropIs.getD 241 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_242 : solanaos_airdropIs.getD 242 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_243 : solanaos_airdropIs.getD 243 .bad = .store 8 1 (.reg 9) 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_244 : solanaos_airdropIs.getD 244 .bad = .store 8 3 (.reg 8) 0x48 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_245 : solanaos_airdropIs.getD 245 .bad = .store 8 4 (.imm 0x1) 0xa0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_246 : solanaos_airdropIs.getD 246 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_247 : solanaos_airdropIs.getD 247 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_248 : solanaos_airdropIs.getD 248 .bad = .lddw 0 0x600000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_249 : solanaos_airdropIs.getD 249 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_250 : solanaos_airdropIs.getD 250 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_251 : solanaos_airdropIs.getD 251 .bad = .lddw 0 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_252 : solanaos_airdropIs.getD 252 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_253 : solanaos_airdropIs.getD 253 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_254 : solanaos_airdropIs.getD 254 .bad = .jmp true 0x30 2 (.imm 0x29) 258 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_255 : solanaos_airdropIs.getD 255 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_256 : solanaos_airdropIs.getD 256 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_257 : solanaos_airdropIs.getD 257 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_258 : solanaos_airdropIs.getD 258 .bad = .load 1 8 3 0x1 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_259 : solanaos_airdropIs.getD 259 .bad = .jmp true 0x50 8 (.imm 0x0) 263 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_260 : solanaos_airdropIs.getD 260 .bad = .lddw 1 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_261 : solanaos_airdropIs.getD 261 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_262 : solanaos_airdropIs.getD 262 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_263 : solanaos_airdropIs.getD 263 .bad = .load 8 8 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_264 : solanaos_airdropIs.getD 264 .bad = .load 8 9 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_265 : solanaos_airdropIs.getD 265 .bad = .load 8 0 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_266 : solanaos_airdropIs.getD 266 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_267 : solanaos_airdropIs.getD 267 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_268 : solanaos_airdropIs.getD 268 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_269 : solanaos_airdropIs.getD 269 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_270 : solanaos_airdropIs.getD 270 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_271 : solanaos_airdropIs.getD 271 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_272 : solanaos_airdropIs.getD 272 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_273 : solanaos_airdropIs.getD 273 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_274 : solanaos_airdropIs.getD 274 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_275 : solanaos_airdropIs.getD 275 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_276 : solanaos_airdropIs.getD 276 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_277 : solanaos_airdropIs.getD 277 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_278 : solanaos_airdropIs.getD 278 .bad = .load 8 9 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_279 : solanaos_airdropIs.getD 279 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_280 : solanaos_airdropIs.getD 280 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_281 : solanaos_airdropIs.getD 281 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_282 : solanaos_airdropIs.getD 282 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_283 : solanaos_airdropIs.getD 283 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_284 : solanaos_airdropIs.getD 284 .bad = .load 8 9 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_285 : solanaos_airdropIs.getD 285 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_286 : solanaos_airdropIs.getD 286 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_287 : solanaos_airdropIs.getD 287 .bad = .load 8 8 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_288 : solanaos_airdropIs.getD 288 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_289 : solanaos_airdropIs.getD 289 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_290 : solanaos_airdropIs.getD 290 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_291 : solanaos_airdropIs.getD 291 .bad = .load 8 8 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_292 : solanaos_airdropIs.getD 292 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_293 : solanaos_airdropIs.getD 293 .bad = .jmp true 0x50 8 (.imm 0x0) 476 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_294 : solanaos_airdropIs.getD 294 .bad = .load 8 8 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_295 : solanaos_airdropIs.getD 295 .bad = .jmp true 0x10 8 (.imm 0x40) 299 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_296 : solanaos_airdropIs.getD 296 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_297 : solanaos_airdropIs.getD 297 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_298 : solanaos_airdropIs.getD 298 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_299 : solanaos_airdropIs.getD 299 .bad = .load 8 8 1 0x60 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_300 : solanaos_airdropIs.getD 300 .bad = .load 8 9 3 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_301 : solanaos_airdropIs.getD 301 .bad = .load 8 0 1 0x68 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_302 : solanaos_airdropIs.getD 302 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_303 : solanaos_airdropIs.getD 303 .bad = .load 8 0 3 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_304 : solanaos_airdropIs.getD 304 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_305 : solanaos_airdropIs.getD 305 .bad = .load 8 0 1 0x70 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_306 : solanaos_airdropIs.getD 306 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_307 : solanaos_airdropIs.getD 307 .bad = .load 8 0 3 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_308 : solanaos_airdropIs.getD 308 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_309 : solanaos_airdropIs.getD 309 .bad = .load 8 0 1 0x78 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_310 : solanaos_airdropIs.getD 310 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_311 : solanaos_airdropIs.getD 311 .bad = .load 8 3 3 0x20 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_312 : solanaos_airdropIs.getD 312 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_313 : solanaos_airdropIs.getD 313 .bad = .load 8 9 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_314 : solanaos_airdropIs.getD 314 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_315 : solanaos_airdropIs.getD 315 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_316 : solanaos_airdropIs.getD 316 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_317 : solanaos_airdropIs.getD 317 .bad = .load 8 9 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_318 : solanaos_airdropIs.getD 318 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_319 : solanaos_airdropIs.getD 319 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_320 : solanaos_airdropIs.getD 320 .bad = .alu true 0xa0 3 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_321 : solanaos_airdropIs.getD 321 .bad = .alu true 0x40 9 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_322 : solanaos_airdropIs.getD 322 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_323 : solanaos_airdropIs.getD 323 .bad = .jmp true 0x50 8 (.imm 0x0) 476 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_324 : solanaos_airdropIs.getD 324 .bad = .load 1 3 4 0x1 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_325 : solanaos_airdropIs.getD 325 .bad = .jmp true 0x50 3 (.imm 0x0) 329 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_326 : solanaos_airdropIs.getD 326 .bad = .lddw 1 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_327 : solanaos_airdropIs.getD 327 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_328 : solanaos_airdropIs.getD 328 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_329 : solanaos_airdropIs.getD 329 .bad = .load 1 3 4 0x2 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_330 : solanaos_airdropIs.getD 330 .bad = .jmp true 0x50 3 (.imm 0x0) 334 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_331 : solanaos_airdropIs.getD 331 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_332 : solanaos_airdropIs.getD 332 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_333 : solanaos_airdropIs.getD 333 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_334 : solanaos_airdropIs.getD 334 .bad = .load 8 3 4 0x28 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_335 : solanaos_airdropIs.getD 335 .bad = .load 8 8 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_336 : solanaos_airdropIs.getD 336 .bad = .load 8 9 4 0x30 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_337 : solanaos_airdropIs.getD 337 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_338 : solanaos_airdropIs.getD 338 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_339 : solanaos_airdropIs.getD 339 .bad = .load 8 0 4 0x38 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_340 : solanaos_airdropIs.getD 340 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_341 : solanaos_airdropIs.getD 341 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_342 : solanaos_airdropIs.getD 342 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_343 : solanaos_airdropIs.getD 343 .bad = .load 8 0 4 0x40 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_344 : solanaos_airdropIs.getD 344 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_345 : solanaos_airdropIs.getD 345 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_346 : solanaos_airdropIs.getD 346 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_347 : solanaos_airdropIs.getD 347 .bad = .alu true 0xa0 3 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_348 : solanaos_airdropIs.getD 348 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_349 : solanaos_airdropIs.getD 349 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_350 : solanaos_airdropIs.getD 350 .bad = .alu true 0x40 3 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_351 : solanaos_airdropIs.getD 351 .bad = .load 8 8 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_352 : solanaos_airdropIs.getD 352 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_353 : solanaos_airdropIs.getD 353 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_354 : solanaos_airdropIs.getD 354 .bad = .load 8 9 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_355 : solanaos_airdropIs.getD 355 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_356 : solanaos_airdropIs.getD 356 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_357 : solanaos_airdropIs.getD 357 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_358 : solanaos_airdropIs.getD 358 .bad = .alu true 0x40 3 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_359 : solanaos_airdropIs.getD 359 .bad = .jmp true 0x50 3 (.imm 0x0) 476 := by decide +kernel

end Spec.Built
