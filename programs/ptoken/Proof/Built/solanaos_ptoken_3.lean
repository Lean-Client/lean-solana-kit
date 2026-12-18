import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 240 to 359. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_240 : solanaos_ptokenIs.getD 240 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_241 : solanaos_ptokenIs.getD 241 .bad = .load 8 8 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_242 : solanaos_ptokenIs.getD 242 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_243 : solanaos_ptokenIs.getD 243 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_244 : solanaos_ptokenIs.getD 244 .bad = .load 8 0 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_245 : solanaos_ptokenIs.getD 245 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_246 : solanaos_ptokenIs.getD 246 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_247 : solanaos_ptokenIs.getD 247 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_248 : solanaos_ptokenIs.getD 248 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_249 : solanaos_ptokenIs.getD 249 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_250 : solanaos_ptokenIs.getD 250 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_251 : solanaos_ptokenIs.getD 251 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_252 : solanaos_ptokenIs.getD 252 .bad = .jmp true 0x10 8 (.imm 0x0) 256 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_253 : solanaos_ptokenIs.getD 253 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_254 : solanaos_ptokenIs.getD 254 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_255 : solanaos_ptokenIs.getD 255 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_256 : solanaos_ptokenIs.getD 256 .bad = .load 8 8 4 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_257 : solanaos_ptokenIs.getD 257 .bad = .jmp true 0x20 9 (.reg 8) 458 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_258 : solanaos_ptokenIs.getD 258 .bad = .load 8 0 1 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_259 : solanaos_ptokenIs.getD 259 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_260 : solanaos_ptokenIs.getD 260 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_261 : solanaos_ptokenIs.getD 261 .bad = .jmp true 0x20 9 (.reg 5) 647 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_262 : solanaos_ptokenIs.getD 262 .bad = .alu true 0x10 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_263 : solanaos_ptokenIs.getD 263 .bad = .store 8 4 (.reg 8) 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_264 : solanaos_ptokenIs.getD 264 .bad = .load 8 8 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_265 : solanaos_ptokenIs.getD 265 .bad = .alu true 0x10 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_266 : solanaos_ptokenIs.getD 266 .bad = .store 8 1 (.reg 8) 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_267 : solanaos_ptokenIs.getD 267 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_268 : solanaos_ptokenIs.getD 268 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_269 : solanaos_ptokenIs.getD 269 .bad = .load 1 8 3 0x1 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_270 : solanaos_ptokenIs.getD 270 .bad = .jmp true 0x10 8 (.imm 0x0) 781 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_271 : solanaos_ptokenIs.getD 271 .bad = .load 1 8 1 0xa := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_272 : solanaos_ptokenIs.getD 272 .bad = .jmp true 0x50 8 (.imm 0x0) 276 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_273 : solanaos_ptokenIs.getD 273 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_274 : solanaos_ptokenIs.getD 274 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_275 : solanaos_ptokenIs.getD 275 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_276 : solanaos_ptokenIs.getD 276 .bad = .load 1 8 4 0x2 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_277 : solanaos_ptokenIs.getD 277 .bad = .jmp true 0x50 8 (.imm 0x0) 281 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_278 : solanaos_ptokenIs.getD 278 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_279 : solanaos_ptokenIs.getD 279 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_280 : solanaos_ptokenIs.getD 280 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_281 : solanaos_ptokenIs.getD 281 .bad = .load 8 8 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_282 : solanaos_ptokenIs.getD 282 .bad = .load 8 0 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_283 : solanaos_ptokenIs.getD 283 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_284 : solanaos_ptokenIs.getD 284 .bad = .load 8 0 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_285 : solanaos_ptokenIs.getD 285 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_286 : solanaos_ptokenIs.getD 286 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_287 : solanaos_ptokenIs.getD 287 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_288 : solanaos_ptokenIs.getD 288 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_289 : solanaos_ptokenIs.getD 289 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_290 : solanaos_ptokenIs.getD 290 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_291 : solanaos_ptokenIs.getD 291 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_292 : solanaos_ptokenIs.getD 292 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_293 : solanaos_ptokenIs.getD 293 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_294 : solanaos_ptokenIs.getD 294 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_295 : solanaos_ptokenIs.getD 295 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_296 : solanaos_ptokenIs.getD 296 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_297 : solanaos_ptokenIs.getD 297 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_298 : solanaos_ptokenIs.getD 298 .bad = .load 8 0 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_299 : solanaos_ptokenIs.getD 299 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_300 : solanaos_ptokenIs.getD 300 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_301 : solanaos_ptokenIs.getD 301 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_302 : solanaos_ptokenIs.getD 302 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_303 : solanaos_ptokenIs.getD 303 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_304 : solanaos_ptokenIs.getD 304 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_305 : solanaos_ptokenIs.getD 305 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_306 : solanaos_ptokenIs.getD 306 .bad = .load 8 8 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_307 : solanaos_ptokenIs.getD 307 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_308 : solanaos_ptokenIs.getD 308 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_309 : solanaos_ptokenIs.getD 309 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_310 : solanaos_ptokenIs.getD 310 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_311 : solanaos_ptokenIs.getD 311 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_312 : solanaos_ptokenIs.getD 312 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_313 : solanaos_ptokenIs.getD 313 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_314 : solanaos_ptokenIs.getD 314 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_315 : solanaos_ptokenIs.getD 315 .bad = .load 8 0 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_316 : solanaos_ptokenIs.getD 316 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_317 : solanaos_ptokenIs.getD 317 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_318 : solanaos_ptokenIs.getD 318 .bad = .load 8 8 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_319 : solanaos_ptokenIs.getD 319 .bad = .jmp true 0x10 8 (.imm 0x48) 323 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_320 : solanaos_ptokenIs.getD 320 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_321 : solanaos_ptokenIs.getD 321 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_322 : solanaos_ptokenIs.getD 322 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_323 : solanaos_ptokenIs.getD 323 .bad = .load 8 8 4 0x28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_324 : solanaos_ptokenIs.getD 324 .bad = .load 8 0 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_325 : solanaos_ptokenIs.getD 325 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_326 : solanaos_ptokenIs.getD 326 .bad = .load 8 0 4 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_327 : solanaos_ptokenIs.getD 327 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_328 : solanaos_ptokenIs.getD 328 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_329 : solanaos_ptokenIs.getD 329 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_330 : solanaos_ptokenIs.getD 330 .bad = .load 8 0 4 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_331 : solanaos_ptokenIs.getD 331 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_332 : solanaos_ptokenIs.getD 332 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_333 : solanaos_ptokenIs.getD 333 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_334 : solanaos_ptokenIs.getD 334 .bad = .load 8 0 4 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_335 : solanaos_ptokenIs.getD 335 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_336 : solanaos_ptokenIs.getD 336 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_337 : solanaos_ptokenIs.getD 337 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_338 : solanaos_ptokenIs.getD 338 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_339 : solanaos_ptokenIs.getD 339 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_340 : solanaos_ptokenIs.getD 340 .bad = .load 8 0 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_341 : solanaos_ptokenIs.getD 341 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_342 : solanaos_ptokenIs.getD 342 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_343 : solanaos_ptokenIs.getD 343 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_344 : solanaos_ptokenIs.getD 344 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_345 : solanaos_ptokenIs.getD 345 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_346 : solanaos_ptokenIs.getD 346 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_347 : solanaos_ptokenIs.getD 347 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_348 : solanaos_ptokenIs.getD 348 .bad = .load 8 8 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_349 : solanaos_ptokenIs.getD 349 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_350 : solanaos_ptokenIs.getD 350 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_351 : solanaos_ptokenIs.getD 351 .bad = .load 8 0 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_352 : solanaos_ptokenIs.getD 352 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_353 : solanaos_ptokenIs.getD 353 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_354 : solanaos_ptokenIs.getD 354 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_355 : solanaos_ptokenIs.getD 355 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_356 : solanaos_ptokenIs.getD 356 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_357 : solanaos_ptokenIs.getD 357 .bad = .load 8 0 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_358 : solanaos_ptokenIs.getD 358 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_359 : solanaos_ptokenIs.getD 359 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel

end Spec.Built
