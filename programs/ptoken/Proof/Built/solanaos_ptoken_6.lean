import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 600 to 719. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_600 : solanaos_ptokenIs.getD 600 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_601 : solanaos_ptokenIs.getD 601 .bad = .load 8 0 4 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_602 : solanaos_ptokenIs.getD 602 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_603 : solanaos_ptokenIs.getD 603 .bad = .load 8 0 1 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_604 : solanaos_ptokenIs.getD 604 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_605 : solanaos_ptokenIs.getD 605 .bad = .load 8 0 4 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_606 : solanaos_ptokenIs.getD 606 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_607 : solanaos_ptokenIs.getD 607 .bad = .load 8 0 1 0x28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_608 : solanaos_ptokenIs.getD 608 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_609 : solanaos_ptokenIs.getD 609 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_610 : solanaos_ptokenIs.getD 610 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_611 : solanaos_ptokenIs.getD 611 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_612 : solanaos_ptokenIs.getD 612 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_613 : solanaos_ptokenIs.getD 613 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_614 : solanaos_ptokenIs.getD 614 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_615 : solanaos_ptokenIs.getD 615 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_616 : solanaos_ptokenIs.getD 616 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_617 : solanaos_ptokenIs.getD 617 .bad = .alu true 0x40 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_618 : solanaos_ptokenIs.getD 618 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_619 : solanaos_ptokenIs.getD 619 .bad = .load 8 8 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_620 : solanaos_ptokenIs.getD 620 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_621 : solanaos_ptokenIs.getD 621 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_622 : solanaos_ptokenIs.getD 622 .bad = .load 8 0 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_623 : solanaos_ptokenIs.getD 623 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_624 : solanaos_ptokenIs.getD 624 .bad = .alu true 0xa0 0 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_625 : solanaos_ptokenIs.getD 625 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_626 : solanaos_ptokenIs.getD 626 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_627 : solanaos_ptokenIs.getD 627 .bad = .alu true 0x40 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_628 : solanaos_ptokenIs.getD 628 .bad = .load 8 0 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_629 : solanaos_ptokenIs.getD 629 .bad = .alu true 0x40 8 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_630 : solanaos_ptokenIs.getD 630 .bad = .jmp true 0x10 8 (.imm 0x0) 634 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_631 : solanaos_ptokenIs.getD 631 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_632 : solanaos_ptokenIs.getD 632 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_633 : solanaos_ptokenIs.getD 633 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_634 : solanaos_ptokenIs.getD 634 .bad = .load 8 8 1 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_635 : solanaos_ptokenIs.getD 635 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_636 : solanaos_ptokenIs.getD 636 .bad = .alu true 0x0 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_637 : solanaos_ptokenIs.getD 637 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_638 : solanaos_ptokenIs.getD 638 .bad = .alu true 0xb0 5 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_639 : solanaos_ptokenIs.getD 639 .bad = .jmp true 0x20 8 (.reg 5) 647 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_640 : solanaos_ptokenIs.getD 640 .bad = .load 8 8 4 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_641 : solanaos_ptokenIs.getD 641 .bad = .alu true 0x0 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_642 : solanaos_ptokenIs.getD 642 .bad = .jmp true 0x20 8 (.reg 9) 647 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_643 : solanaos_ptokenIs.getD 643 .bad = .store 8 1 (.reg 5) 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_644 : solanaos_ptokenIs.getD 644 .bad = .store 8 4 (.reg 9) 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_645 : solanaos_ptokenIs.getD 645 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_646 : solanaos_ptokenIs.getD 646 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_647 : solanaos_ptokenIs.getD 647 .bad = .lddw 0 0x1800000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_648 : solanaos_ptokenIs.getD 648 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_649 : solanaos_ptokenIs.getD 649 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_650 : solanaos_ptokenIs.getD 650 .bad = .load 1 8 1 0x9 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_651 : solanaos_ptokenIs.getD 651 .bad = .jmp true 0x10 8 (.imm 0x0) 781 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_652 : solanaos_ptokenIs.getD 652 .bad = .load 1 8 1 0xa := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_653 : solanaos_ptokenIs.getD 653 .bad = .jmp true 0x50 8 (.imm 0x0) 657 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_654 : solanaos_ptokenIs.getD 654 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_655 : solanaos_ptokenIs.getD 655 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_656 : solanaos_ptokenIs.getD 656 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_657 : solanaos_ptokenIs.getD 657 .bad = .load 8 8 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_658 : solanaos_ptokenIs.getD 658 .bad = .load 8 9 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_659 : solanaos_ptokenIs.getD 659 .bad = .load 8 0 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_660 : solanaos_ptokenIs.getD 660 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_661 : solanaos_ptokenIs.getD 661 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_662 : solanaos_ptokenIs.getD 662 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_663 : solanaos_ptokenIs.getD 663 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_664 : solanaos_ptokenIs.getD 664 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_665 : solanaos_ptokenIs.getD 665 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_666 : solanaos_ptokenIs.getD 666 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_667 : solanaos_ptokenIs.getD 667 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_668 : solanaos_ptokenIs.getD 668 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_669 : solanaos_ptokenIs.getD 669 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_670 : solanaos_ptokenIs.getD 670 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_671 : solanaos_ptokenIs.getD 671 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_672 : solanaos_ptokenIs.getD 672 .bad = .load 8 9 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_673 : solanaos_ptokenIs.getD 673 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_674 : solanaos_ptokenIs.getD 674 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_675 : solanaos_ptokenIs.getD 675 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_676 : solanaos_ptokenIs.getD 676 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_677 : solanaos_ptokenIs.getD 677 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_678 : solanaos_ptokenIs.getD 678 .bad = .load 8 9 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_679 : solanaos_ptokenIs.getD 679 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_680 : solanaos_ptokenIs.getD 680 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_681 : solanaos_ptokenIs.getD 681 .bad = .load 8 8 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_682 : solanaos_ptokenIs.getD 682 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_683 : solanaos_ptokenIs.getD 683 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_684 : solanaos_ptokenIs.getD 684 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_685 : solanaos_ptokenIs.getD 685 .bad = .load 8 8 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_686 : solanaos_ptokenIs.getD 686 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_687 : solanaos_ptokenIs.getD 687 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_688 : solanaos_ptokenIs.getD 688 .bad = .load 8 8 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_689 : solanaos_ptokenIs.getD 689 .bad = .jmp true 0x10 8 (.imm 0x48) 693 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_690 : solanaos_ptokenIs.getD 690 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_691 : solanaos_ptokenIs.getD 691 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_692 : solanaos_ptokenIs.getD 692 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_693 : solanaos_ptokenIs.getD 693 .bad = .load 8 8 1 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_694 : solanaos_ptokenIs.getD 694 .bad = .load 8 9 1 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_695 : solanaos_ptokenIs.getD 695 .bad = .load 8 0 1 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_696 : solanaos_ptokenIs.getD 696 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_697 : solanaos_ptokenIs.getD 697 .bad = .load 8 0 1 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_698 : solanaos_ptokenIs.getD 698 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_699 : solanaos_ptokenIs.getD 699 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_700 : solanaos_ptokenIs.getD 700 .bad = .load 8 9 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_701 : solanaos_ptokenIs.getD 701 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_702 : solanaos_ptokenIs.getD 702 .bad = .alu true 0x40 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_703 : solanaos_ptokenIs.getD 703 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_704 : solanaos_ptokenIs.getD 704 .bad = .jmp true 0x50 8 (.imm 0x0) 837 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_705 : solanaos_ptokenIs.getD 705 .bad = .load 8 8 4 0x28 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_706 : solanaos_ptokenIs.getD 706 .bad = .load 8 9 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_707 : solanaos_ptokenIs.getD 707 .bad = .load 8 0 4 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_708 : solanaos_ptokenIs.getD 708 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_709 : solanaos_ptokenIs.getD 709 .bad = .load 8 0 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_710 : solanaos_ptokenIs.getD 710 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_711 : solanaos_ptokenIs.getD 711 .bad = .load 8 0 4 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_712 : solanaos_ptokenIs.getD 712 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_713 : solanaos_ptokenIs.getD 713 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_714 : solanaos_ptokenIs.getD 714 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_715 : solanaos_ptokenIs.getD 715 .bad = .load 8 0 4 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_716 : solanaos_ptokenIs.getD 716 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_717 : solanaos_ptokenIs.getD 717 .bad = .load 8 0 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_718 : solanaos_ptokenIs.getD 718 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_719 : solanaos_ptokenIs.getD 719 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel

end Spec.Built
