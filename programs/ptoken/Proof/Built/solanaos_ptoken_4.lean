import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 360 to 479. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_360 : solanaos_ptokenIs.getD 360 .bad = .load 8 8 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_361 : solanaos_ptokenIs.getD 361 .bad = .jmp true 0x10 8 (.imm 0x48) 365 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_362 : solanaos_ptokenIs.getD 362 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_363 : solanaos_ptokenIs.getD 363 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_364 : solanaos_ptokenIs.getD 364 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_365 : solanaos_ptokenIs.getD 365 .bad = .load 8 8 1 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_366 : solanaos_ptokenIs.getD 366 .bad = .load 8 0 3 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_367 : solanaos_ptokenIs.getD 367 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_368 : solanaos_ptokenIs.getD 368 .bad = .load 8 0 1 0x88 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_369 : solanaos_ptokenIs.getD 369 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_370 : solanaos_ptokenIs.getD 370 .bad = .load 8 0 3 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_371 : solanaos_ptokenIs.getD 371 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_372 : solanaos_ptokenIs.getD 372 .bad = .load 8 0 1 0x90 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_373 : solanaos_ptokenIs.getD 373 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_374 : solanaos_ptokenIs.getD 374 .bad = .load 8 0 3 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_375 : solanaos_ptokenIs.getD 375 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_376 : solanaos_ptokenIs.getD 376 .bad = .load 8 0 1 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_377 : solanaos_ptokenIs.getD 377 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_378 : solanaos_ptokenIs.getD 378 .bad = .load 8 0 3 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_379 : solanaos_ptokenIs.getD 379 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_380 : solanaos_ptokenIs.getD 380 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_381 : solanaos_ptokenIs.getD 381 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_382 : solanaos_ptokenIs.getD 382 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_383 : solanaos_ptokenIs.getD 383 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_384 : solanaos_ptokenIs.getD 384 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_385 : solanaos_ptokenIs.getD 385 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_386 : solanaos_ptokenIs.getD 386 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_387 : solanaos_ptokenIs.getD 387 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_388 : solanaos_ptokenIs.getD 388 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_389 : solanaos_ptokenIs.getD 389 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_390 : solanaos_ptokenIs.getD 390 .bad = .load 8 8 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_391 : solanaos_ptokenIs.getD 391 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_392 : solanaos_ptokenIs.getD 392 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_393 : solanaos_ptokenIs.getD 393 .bad = .load 8 0 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_394 : solanaos_ptokenIs.getD 394 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_395 : solanaos_ptokenIs.getD 395 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_396 : solanaos_ptokenIs.getD 396 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_397 : solanaos_ptokenIs.getD 397 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_398 : solanaos_ptokenIs.getD 398 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_399 : solanaos_ptokenIs.getD 399 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_400 : solanaos_ptokenIs.getD 400 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_401 : solanaos_ptokenIs.getD 401 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_402 : solanaos_ptokenIs.getD 402 .bad = .load 8 8 1 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_403 : solanaos_ptokenIs.getD 403 .bad = .load 8 0 4 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_404 : solanaos_ptokenIs.getD 404 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_405 : solanaos_ptokenIs.getD 405 .bad = .load 8 0 1 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_406 : solanaos_ptokenIs.getD 406 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_407 : solanaos_ptokenIs.getD 407 .bad = .load 8 0 4 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_408 : solanaos_ptokenIs.getD 408 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_409 : solanaos_ptokenIs.getD 409 .bad = .load 8 0 1 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_410 : solanaos_ptokenIs.getD 410 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_411 : solanaos_ptokenIs.getD 411 .bad = .load 8 0 4 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_412 : solanaos_ptokenIs.getD 412 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_413 : solanaos_ptokenIs.getD 413 .bad = .load 8 0 1 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_414 : solanaos_ptokenIs.getD 414 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_415 : solanaos_ptokenIs.getD 415 .bad = .load 8 0 4 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_416 : solanaos_ptokenIs.getD 416 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_417 : solanaos_ptokenIs.getD 417 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_418 : solanaos_ptokenIs.getD 418 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_419 : solanaos_ptokenIs.getD 419 .bad = .load 8 0 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_420 : solanaos_ptokenIs.getD 420 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_421 : solanaos_ptokenIs.getD 421 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_422 : solanaos_ptokenIs.getD 422 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_423 : solanaos_ptokenIs.getD 423 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_424 : solanaos_ptokenIs.getD 424 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_425 : solanaos_ptokenIs.getD 425 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_426 : solanaos_ptokenIs.getD 426 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_427 : solanaos_ptokenIs.getD 427 .bad = .load 8 8 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_428 : solanaos_ptokenIs.getD 428 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_429 : solanaos_ptokenIs.getD 429 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_430 : solanaos_ptokenIs.getD 430 .bad = .load 8 0 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_431 : solanaos_ptokenIs.getD 431 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_432 : solanaos_ptokenIs.getD 432 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_433 : solanaos_ptokenIs.getD 433 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_434 : solanaos_ptokenIs.getD 434 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_435 : solanaos_ptokenIs.getD 435 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_436 : solanaos_ptokenIs.getD 436 .bad = .load 8 0 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_437 : solanaos_ptokenIs.getD 437 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_438 : solanaos_ptokenIs.getD 438 .bad = .jmp true 0x10 8 (.imm 0x0) 442 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_439 : solanaos_ptokenIs.getD 439 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_440 : solanaos_ptokenIs.getD 440 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_441 : solanaos_ptokenIs.getD 441 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_442 : solanaos_ptokenIs.getD 442 .bad = .load 8 8 1 0xa0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_443 : solanaos_ptokenIs.getD 443 .bad = .jmp true 0x20 9 (.reg 8) 458 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_444 : solanaos_ptokenIs.getD 444 .bad = .load 8 0 4 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_445 : solanaos_ptokenIs.getD 445 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_446 : solanaos_ptokenIs.getD 446 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_447 : solanaos_ptokenIs.getD 447 .bad = .alu true 0x10 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_448 : solanaos_ptokenIs.getD 448 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_449 : solanaos_ptokenIs.getD 449 .bad = .load 8 8 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_450 : solanaos_ptokenIs.getD 450 .bad = .alu true 0x0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_451 : solanaos_ptokenIs.getD 451 .bad = .load 8 0 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_452 : solanaos_ptokenIs.getD 452 .bad = .jmp true 0x20 0 (.reg 8) 647 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_453 : solanaos_ptokenIs.getD 453 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_454 : solanaos_ptokenIs.getD 454 .bad = .store 8 1 (.reg 5) 0xa0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_455 : solanaos_ptokenIs.getD 455 .bad = .store 8 4 (.reg 8) 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_456 : solanaos_ptokenIs.getD 456 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_457 : solanaos_ptokenIs.getD 457 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_458 : solanaos_ptokenIs.getD 458 .bad = .lddw 0 0x600000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_459 : solanaos_ptokenIs.getD 459 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_460 : solanaos_ptokenIs.getD 460 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_461 : solanaos_ptokenIs.getD 461 .bad = .load 1 8 3 0x1 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_462 : solanaos_ptokenIs.getD 462 .bad = .jmp true 0x10 8 (.imm 0x0) 781 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_463 : solanaos_ptokenIs.getD 463 .bad = .load 1 8 1 0xa := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_464 : solanaos_ptokenIs.getD 464 .bad = .jmp true 0x50 8 (.imm 0x0) 468 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_465 : solanaos_ptokenIs.getD 465 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_466 : solanaos_ptokenIs.getD 466 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_467 : solanaos_ptokenIs.getD 467 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_468 : solanaos_ptokenIs.getD 468 .bad = .load 1 8 4 0x2 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_469 : solanaos_ptokenIs.getD 469 .bad = .jmp true 0x50 8 (.imm 0x0) 473 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_470 : solanaos_ptokenIs.getD 470 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_471 : solanaos_ptokenIs.getD 471 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_472 : solanaos_ptokenIs.getD 472 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_473 : solanaos_ptokenIs.getD 473 .bad = .load 8 8 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_474 : solanaos_ptokenIs.getD 474 .bad = .load 8 0 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_475 : solanaos_ptokenIs.getD 475 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_476 : solanaos_ptokenIs.getD 476 .bad = .load 8 0 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_477 : solanaos_ptokenIs.getD 477 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_478 : solanaos_ptokenIs.getD 478 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_479 : solanaos_ptokenIs.getD 479 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel

end Spec.Built
