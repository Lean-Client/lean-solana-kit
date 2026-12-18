import Proof.Built.solanaos_airdrop_0

/-! solanaos_airdrop: instructions 360 to 479. -/

namespace Spec.Built

@[simp high] theorem solanaos_airdropIs_360 : solanaos_airdropIs.getD 360 .bad = .load 8 3 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_361 : solanaos_airdropIs.getD 361 .bad = .jmp true 0x10 3 (.imm 0x50) 365 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_362 : solanaos_airdropIs.getD 362 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_363 : solanaos_airdropIs.getD 363 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_364 : solanaos_airdropIs.getD 364 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_365 : solanaos_airdropIs.getD 365 .bad = .load 8 3 4 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_366 : solanaos_airdropIs.getD 366 .bad = .load 8 8 4 0x60 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_367 : solanaos_airdropIs.getD 367 .bad = .load 8 9 4 0x68 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_368 : solanaos_airdropIs.getD 368 .bad = .load 8 0 4 0x70 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_369 : solanaos_airdropIs.getD 369 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_370 : solanaos_airdropIs.getD 370 .bad = .alu true 0x40 3 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_371 : solanaos_airdropIs.getD 371 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_372 : solanaos_airdropIs.getD 372 .bad = .alu true 0x40 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_373 : solanaos_airdropIs.getD 373 .bad = .alu true 0x40 3 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_374 : solanaos_airdropIs.getD 374 .bad = .jmp true 0x50 3 (.imm 0x0) 455 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_375 : solanaos_airdropIs.getD 375 .bad = .load 8 0 6 0x29 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_376 : solanaos_airdropIs.getD 376 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_377 : solanaos_airdropIs.getD 377 .bad = .load 8 8 1 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_378 : solanaos_airdropIs.getD 378 .bad = .load 8 9 1 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_379 : solanaos_airdropIs.getD 379 .bad = .load 8 3 1 0x20 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_380 : solanaos_airdropIs.getD 380 .bad = .load 8 0 1 0x28 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_381 : solanaos_airdropIs.getD 381 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_382 : solanaos_airdropIs.getD 382 .bad = .store 8 4 (.reg 8) 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_383 : solanaos_airdropIs.getD 383 .bad = .store 8 4 (.reg 9) 0x60 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_384 : solanaos_airdropIs.getD 384 .bad = .store 8 4 (.reg 3) 0x68 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_385 : solanaos_airdropIs.getD 385 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_386 : solanaos_airdropIs.getD 386 .bad = .store 8 4 (.reg 5) 0x70 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_387 : solanaos_airdropIs.getD 387 .bad = .load 8 3 6 0x9 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_388 : solanaos_airdropIs.getD 388 .bad = .load 8 8 6 0x11 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_389 : solanaos_airdropIs.getD 389 .bad = .load 8 9 6 0x19 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_390 : solanaos_airdropIs.getD 390 .bad = .load 8 0 6 0x21 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_391 : solanaos_airdropIs.getD 391 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_392 : solanaos_airdropIs.getD 392 .bad = .store 8 4 (.reg 3) 0x78 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_393 : solanaos_airdropIs.getD 393 .bad = .store 8 4 (.reg 8) 0x80 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_394 : solanaos_airdropIs.getD 394 .bad = .store 8 4 (.reg 9) 0x88 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_395 : solanaos_airdropIs.getD 395 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_396 : solanaos_airdropIs.getD 396 .bad = .store 8 4 (.reg 5) 0x90 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_397 : solanaos_airdropIs.getD 397 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_398 : solanaos_airdropIs.getD 398 .bad = .store 8 4 (.reg 5) 0x98 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_399 : solanaos_airdropIs.getD 399 .bad = .store 8 4 (.imm 0x0) 0xa0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_400 : solanaos_airdropIs.getD 400 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_401 : solanaos_airdropIs.getD 401 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_402 : solanaos_airdropIs.getD 402 .bad = .jmp true 0x30 2 (.imm 0x21) 406 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_403 : solanaos_airdropIs.getD 403 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_404 : solanaos_airdropIs.getD 404 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_405 : solanaos_airdropIs.getD 405 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_406 : solanaos_airdropIs.getD 406 .bad = .load 1 2 1 0x9 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_407 : solanaos_airdropIs.getD 407 .bad = .jmp true 0x50 2 (.imm 0x0) 411 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_408 : solanaos_airdropIs.getD 408 .bad = .lddw 1 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_409 : solanaos_airdropIs.getD 409 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_410 : solanaos_airdropIs.getD 410 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_411 : solanaos_airdropIs.getD 411 .bad = .load 1 2 1 0xa := by decide +kernel
@[simp high] theorem solanaos_airdropIs_412 : solanaos_airdropIs.getD 412 .bad = .jmp true 0x50 2 (.imm 0x0) 416 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_413 : solanaos_airdropIs.getD 413 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_414 : solanaos_airdropIs.getD 414 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_415 : solanaos_airdropIs.getD 415 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_416 : solanaos_airdropIs.getD 416 .bad = .load 1 2 4 0x1 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_417 : solanaos_airdropIs.getD 417 .bad = .jmp true 0x50 2 (.imm 0x0) 421 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_418 : solanaos_airdropIs.getD 418 .bad = .lddw 1 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_419 : solanaos_airdropIs.getD 419 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_420 : solanaos_airdropIs.getD 420 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_421 : solanaos_airdropIs.getD 421 .bad = .load 8 2 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_422 : solanaos_airdropIs.getD 422 .bad = .load 8 3 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_423 : solanaos_airdropIs.getD 423 .bad = .load 8 8 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_424 : solanaos_airdropIs.getD 424 .bad = .load 8 9 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_425 : solanaos_airdropIs.getD 425 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_426 : solanaos_airdropIs.getD 426 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_427 : solanaos_airdropIs.getD 427 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_428 : solanaos_airdropIs.getD 428 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_429 : solanaos_airdropIs.getD 429 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_430 : solanaos_airdropIs.getD 430 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_431 : solanaos_airdropIs.getD 431 .bad = .load 8 7 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_432 : solanaos_airdropIs.getD 432 .bad = .alu true 0xa0 2 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_433 : solanaos_airdropIs.getD 433 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_434 : solanaos_airdropIs.getD 434 .bad = .alu true 0x40 2 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_435 : solanaos_airdropIs.getD 435 .bad = .load 8 3 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_436 : solanaos_airdropIs.getD 436 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_437 : solanaos_airdropIs.getD 437 .bad = .alu true 0xa0 3 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_438 : solanaos_airdropIs.getD 438 .bad = .alu true 0xa0 7 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_439 : solanaos_airdropIs.getD 439 .bad = .alu true 0x40 3 (.reg 7) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_440 : solanaos_airdropIs.getD 440 .bad = .alu true 0x40 2 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_441 : solanaos_airdropIs.getD 441 .bad = .jmp true 0x50 2 (.imm 0x0) 476 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_442 : solanaos_airdropIs.getD 442 .bad = .load 8 2 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_443 : solanaos_airdropIs.getD 443 .bad = .jmp true 0x10 2 (.imm 0x40) 447 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_444 : solanaos_airdropIs.getD 444 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_445 : solanaos_airdropIs.getD 445 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_446 : solanaos_airdropIs.getD 446 .bad = .ja 479 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_447 : solanaos_airdropIs.getD 447 .bad = .load 8 2 1 0x60 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_448 : solanaos_airdropIs.getD 448 .bad = .load 8 3 1 0x68 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_449 : solanaos_airdropIs.getD 449 .bad = .load 8 7 1 0x70 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_450 : solanaos_airdropIs.getD 450 .bad = .load 8 8 1 0x78 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_451 : solanaos_airdropIs.getD 451 .bad = .alu true 0x40 2 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_452 : solanaos_airdropIs.getD 452 .bad = .alu true 0x40 7 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_453 : solanaos_airdropIs.getD 453 .bad = .alu true 0x40 2 (.reg 7) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_454 : solanaos_airdropIs.getD 454 .bad = .jmp true 0x10 2 (.imm 0x0) 458 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_455 : solanaos_airdropIs.getD 455 .bad = .lddw 0 0x900000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_456 : solanaos_airdropIs.getD 456 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_457 : solanaos_airdropIs.getD 457 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_458 : solanaos_airdropIs.getD 458 .bad = .load 8 2 4 0x8 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_459 : solanaos_airdropIs.getD 459 .bad = .load 8 3 4 0x10 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_460 : solanaos_airdropIs.getD 460 .bad = .load 8 7 4 0x18 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_461 : solanaos_airdropIs.getD 461 .bad = .load 8 4 4 0x20 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_462 : solanaos_airdropIs.getD 462 .bad = .store 8 1 (.reg 2) 0x60 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_463 : solanaos_airdropIs.getD 463 .bad = .store 8 1 (.reg 3) 0x68 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_464 : solanaos_airdropIs.getD 464 .bad = .store 8 1 (.reg 7) 0x70 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_465 : solanaos_airdropIs.getD 465 .bad = .store 8 1 (.reg 4) 0x78 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_466 : solanaos_airdropIs.getD 466 .bad = .load 8 2 6 0x9 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_467 : solanaos_airdropIs.getD 467 .bad = .load 8 3 6 0x11 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_468 : solanaos_airdropIs.getD 468 .bad = .load 8 4 6 0x19 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_469 : solanaos_airdropIs.getD 469 .bad = .load 8 6 6 0x21 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_470 : solanaos_airdropIs.getD 470 .bad = .store 8 1 (.reg 2) 0x80 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_471 : solanaos_airdropIs.getD 471 .bad = .store 8 1 (.reg 3) 0x88 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_472 : solanaos_airdropIs.getD 472 .bad = .store 8 1 (.reg 4) 0x90 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_473 : solanaos_airdropIs.getD 473 .bad = .store 8 1 (.reg 6) 0x98 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_474 : solanaos_airdropIs.getD 474 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_airdropIs_475 : solanaos_airdropIs.getD 475 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_476 : solanaos_airdropIs.getD 476 .bad = .lddw 0 0x1200000000 := by decide +kernel
@[simp high] theorem solanaos_airdropIs_477 : solanaos_airdropIs.getD 477 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_airdropIs_478 : solanaos_airdropIs.getD 478 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_airdropIs_479 : solanaos_airdropIs.getD 479 .bad = .alu true 0xb0 0 (.reg 1) := by decide +kernel

end Spec.Built
