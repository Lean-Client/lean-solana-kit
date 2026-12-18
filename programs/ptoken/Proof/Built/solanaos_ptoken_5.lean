import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 480 to 599. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_480 : solanaos_ptokenIs.getD 480 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_481 : solanaos_ptokenIs.getD 481 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_482 : solanaos_ptokenIs.getD 482 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_483 : solanaos_ptokenIs.getD 483 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_484 : solanaos_ptokenIs.getD 484 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_485 : solanaos_ptokenIs.getD 485 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_486 : solanaos_ptokenIs.getD 486 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_487 : solanaos_ptokenIs.getD 487 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_488 : solanaos_ptokenIs.getD 488 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_489 : solanaos_ptokenIs.getD 489 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_490 : solanaos_ptokenIs.getD 490 .bad = .load 8 0 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_491 : solanaos_ptokenIs.getD 491 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_492 : solanaos_ptokenIs.getD 492 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_493 : solanaos_ptokenIs.getD 493 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_494 : solanaos_ptokenIs.getD 494 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_495 : solanaos_ptokenIs.getD 495 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_496 : solanaos_ptokenIs.getD 496 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_497 : solanaos_ptokenIs.getD 497 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_498 : solanaos_ptokenIs.getD 498 .bad = .load 8 8 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_499 : solanaos_ptokenIs.getD 499 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_500 : solanaos_ptokenIs.getD 500 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_501 : solanaos_ptokenIs.getD 501 .bad = .load 8 0 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_502 : solanaos_ptokenIs.getD 502 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_503 : solanaos_ptokenIs.getD 503 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_504 : solanaos_ptokenIs.getD 504 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_505 : solanaos_ptokenIs.getD 505 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_506 : solanaos_ptokenIs.getD 506 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_507 : solanaos_ptokenIs.getD 507 .bad = .load 8 0 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_508 : solanaos_ptokenIs.getD 508 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_509 : solanaos_ptokenIs.getD 509 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_510 : solanaos_ptokenIs.getD 510 .bad = .load 8 8 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_511 : solanaos_ptokenIs.getD 511 .bad = .jmp true 0x10 8 (.imm 0x30) 515 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_512 : solanaos_ptokenIs.getD 512 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_513 : solanaos_ptokenIs.getD 513 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_514 : solanaos_ptokenIs.getD 514 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_515 : solanaos_ptokenIs.getD 515 .bad = .load 8 8 4 0x28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_516 : solanaos_ptokenIs.getD 516 .bad = .load 8 0 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_517 : solanaos_ptokenIs.getD 517 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_518 : solanaos_ptokenIs.getD 518 .bad = .load 8 0 4 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_519 : solanaos_ptokenIs.getD 519 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_520 : solanaos_ptokenIs.getD 520 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_521 : solanaos_ptokenIs.getD 521 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_522 : solanaos_ptokenIs.getD 522 .bad = .load 8 0 4 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_523 : solanaos_ptokenIs.getD 523 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_524 : solanaos_ptokenIs.getD 524 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_525 : solanaos_ptokenIs.getD 525 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_526 : solanaos_ptokenIs.getD 526 .bad = .load 8 0 4 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_527 : solanaos_ptokenIs.getD 527 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_528 : solanaos_ptokenIs.getD 528 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_529 : solanaos_ptokenIs.getD 529 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_530 : solanaos_ptokenIs.getD 530 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_531 : solanaos_ptokenIs.getD 531 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_532 : solanaos_ptokenIs.getD 532 .bad = .load 8 0 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_533 : solanaos_ptokenIs.getD 533 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_534 : solanaos_ptokenIs.getD 534 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_535 : solanaos_ptokenIs.getD 535 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_536 : solanaos_ptokenIs.getD 536 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_537 : solanaos_ptokenIs.getD 537 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_538 : solanaos_ptokenIs.getD 538 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_539 : solanaos_ptokenIs.getD 539 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_540 : solanaos_ptokenIs.getD 540 .bad = .load 8 8 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_541 : solanaos_ptokenIs.getD 541 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_542 : solanaos_ptokenIs.getD 542 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_543 : solanaos_ptokenIs.getD 543 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_544 : solanaos_ptokenIs.getD 544 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_545 : solanaos_ptokenIs.getD 545 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_546 : solanaos_ptokenIs.getD 546 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_547 : solanaos_ptokenIs.getD 547 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_548 : solanaos_ptokenIs.getD 548 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_549 : solanaos_ptokenIs.getD 549 .bad = .load 8 0 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_550 : solanaos_ptokenIs.getD 550 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_551 : solanaos_ptokenIs.getD 551 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_552 : solanaos_ptokenIs.getD 552 .bad = .load 8 8 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_553 : solanaos_ptokenIs.getD 553 .bad = .jmp true 0x10 8 (.imm 0x48) 557 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_554 : solanaos_ptokenIs.getD 554 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_555 : solanaos_ptokenIs.getD 555 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_556 : solanaos_ptokenIs.getD 556 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_557 : solanaos_ptokenIs.getD 557 .bad = .load 8 8 1 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_558 : solanaos_ptokenIs.getD 558 .bad = .load 8 0 3 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_559 : solanaos_ptokenIs.getD 559 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_560 : solanaos_ptokenIs.getD 560 .bad = .load 8 0 1 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_561 : solanaos_ptokenIs.getD 561 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_562 : solanaos_ptokenIs.getD 562 .bad = .load 8 0 3 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_563 : solanaos_ptokenIs.getD 563 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_564 : solanaos_ptokenIs.getD 564 .bad = .load 8 0 1 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_565 : solanaos_ptokenIs.getD 565 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_566 : solanaos_ptokenIs.getD 566 .bad = .load 8 0 3 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_567 : solanaos_ptokenIs.getD 567 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_568 : solanaos_ptokenIs.getD 568 .bad = .load 8 0 1 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_569 : solanaos_ptokenIs.getD 569 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_570 : solanaos_ptokenIs.getD 570 .bad = .load 8 0 3 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_571 : solanaos_ptokenIs.getD 571 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_572 : solanaos_ptokenIs.getD 572 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_573 : solanaos_ptokenIs.getD 573 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_574 : solanaos_ptokenIs.getD 574 .bad = .load 8 0 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_575 : solanaos_ptokenIs.getD 575 .bad = .load 8 5 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_576 : solanaos_ptokenIs.getD 576 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_577 : solanaos_ptokenIs.getD 577 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_578 : solanaos_ptokenIs.getD 578 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_579 : solanaos_ptokenIs.getD 579 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_580 : solanaos_ptokenIs.getD 580 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_581 : solanaos_ptokenIs.getD 581 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_582 : solanaos_ptokenIs.getD 582 .bad = .load 8 8 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_583 : solanaos_ptokenIs.getD 583 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_584 : solanaos_ptokenIs.getD 584 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_585 : solanaos_ptokenIs.getD 585 .bad = .load 8 0 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_586 : solanaos_ptokenIs.getD 586 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_587 : solanaos_ptokenIs.getD 587 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_588 : solanaos_ptokenIs.getD 588 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_589 : solanaos_ptokenIs.getD 589 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_590 : solanaos_ptokenIs.getD 590 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_591 : solanaos_ptokenIs.getD 591 .bad = .load 8 0 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_592 : solanaos_ptokenIs.getD 592 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_593 : solanaos_ptokenIs.getD 593 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_594 : solanaos_ptokenIs.getD 594 .bad = .load 8 8 4 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_595 : solanaos_ptokenIs.getD 595 .bad = .load 8 0 1 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_596 : solanaos_ptokenIs.getD 596 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_597 : solanaos_ptokenIs.getD 597 .bad = .load 8 0 4 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_598 : solanaos_ptokenIs.getD 598 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_599 : solanaos_ptokenIs.getD 599 .bad = .load 8 0 1 0x18 := by decide +kernel

end Spec.Built
