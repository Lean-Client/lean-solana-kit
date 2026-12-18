import Proof.Built.solanaos_ptoken_0

/-! solanaos_ptoken: instructions 720 to 839. -/

namespace Spec.Built

@[simp high] theorem solanaos_ptokenIs_720 : solanaos_ptokenIs.getD 720 .bad = .load 8 9 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_721 : solanaos_ptokenIs.getD 721 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_722 : solanaos_ptokenIs.getD 722 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_723 : solanaos_ptokenIs.getD 723 .bad = .alu true 0xb0 0 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_724 : solanaos_ptokenIs.getD 724 .bad = .alu true 0x40 0 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_725 : solanaos_ptokenIs.getD 725 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_726 : solanaos_ptokenIs.getD 726 .bad = .load 8 9 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_727 : solanaos_ptokenIs.getD 727 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_728 : solanaos_ptokenIs.getD 728 .bad = .alu true 0xa0 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_729 : solanaos_ptokenIs.getD 729 .bad = .load 8 8 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_730 : solanaos_ptokenIs.getD 730 .bad = .load 8 5 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_731 : solanaos_ptokenIs.getD 731 .bad = .alu true 0xa0 8 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_732 : solanaos_ptokenIs.getD 732 .bad = .alu true 0x40 9 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_733 : solanaos_ptokenIs.getD 733 .bad = .load 8 8 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_734 : solanaos_ptokenIs.getD 734 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_735 : solanaos_ptokenIs.getD 735 .bad = .jmp true 0x50 8 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_736 : solanaos_ptokenIs.getD 736 .bad = .load 8 8 4 0x50 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_737 : solanaos_ptokenIs.getD 737 .bad = .jmp true 0x10 8 (.imm 0x30) 741 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_738 : solanaos_ptokenIs.getD 738 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_739 : solanaos_ptokenIs.getD 739 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_740 : solanaos_ptokenIs.getD 740 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_741 : solanaos_ptokenIs.getD 741 .bad = .load 8 8 4 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_742 : solanaos_ptokenIs.getD 742 .bad = .load 8 9 4 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_743 : solanaos_ptokenIs.getD 743 .bad = .load 8 0 4 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_744 : solanaos_ptokenIs.getD 744 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_745 : solanaos_ptokenIs.getD 745 .bad = .load 8 0 4 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_746 : solanaos_ptokenIs.getD 746 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_747 : solanaos_ptokenIs.getD 747 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_748 : solanaos_ptokenIs.getD 748 .bad = .load 8 9 10 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_749 : solanaos_ptokenIs.getD 749 .bad = .load 8 5 10 0xffffffffffffffd8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_750 : solanaos_ptokenIs.getD 750 .bad = .alu true 0x40 9 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_751 : solanaos_ptokenIs.getD 751 .bad = .alu true 0x40 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_752 : solanaos_ptokenIs.getD 752 .bad = .jmp true 0x10 8 (.imm 0x0) 778 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_753 : solanaos_ptokenIs.getD 753 .bad = .load 8 8 4 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_754 : solanaos_ptokenIs.getD 754 .bad = .load 8 9 4 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_755 : solanaos_ptokenIs.getD 755 .bad = .load 8 0 4 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_756 : solanaos_ptokenIs.getD 756 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_757 : solanaos_ptokenIs.getD 757 .bad = .load 8 0 4 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_758 : solanaos_ptokenIs.getD 758 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_759 : solanaos_ptokenIs.getD 759 .bad = .store 8 1 (.reg 8) 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_760 : solanaos_ptokenIs.getD 760 .bad = .store 8 1 (.reg 9) 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_761 : solanaos_ptokenIs.getD 761 .bad = .load 8 5 10 0xfffffffffffffff8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_762 : solanaos_ptokenIs.getD 762 .bad = .store 8 1 (.reg 5) 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_763 : solanaos_ptokenIs.getD 763 .bad = .load 8 5 10 0xffffffffffffffe8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_764 : solanaos_ptokenIs.getD 764 .bad = .store 8 1 (.reg 5) 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_765 : solanaos_ptokenIs.getD 765 .bad = .load 8 8 3 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_766 : solanaos_ptokenIs.getD 766 .bad = .load 8 9 3 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_767 : solanaos_ptokenIs.getD 767 .bad = .load 8 0 3 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_768 : solanaos_ptokenIs.getD 768 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_769 : solanaos_ptokenIs.getD 769 .bad = .load 8 3 3 0x20 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_770 : solanaos_ptokenIs.getD 770 .bad = .store 8 1 (.reg 8) 0x80 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_771 : solanaos_ptokenIs.getD 771 .bad = .store 8 1 (.reg 9) 0x88 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_772 : solanaos_ptokenIs.getD 772 .bad = .load 8 5 10 0xffffffffffffffd0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_773 : solanaos_ptokenIs.getD 773 .bad = .store 8 1 (.reg 5) 0x90 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_774 : solanaos_ptokenIs.getD 774 .bad = .store 8 1 (.reg 3) 0x98 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_775 : solanaos_ptokenIs.getD 775 .bad = .store 8 1 (.imm 0x0) 0xa0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_776 : solanaos_ptokenIs.getD 776 .bad = .alu true 0xb0 0 (.imm 0x0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_777 : solanaos_ptokenIs.getD 777 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_778 : solanaos_ptokenIs.getD 778 .bad = .lddw 0 0xa00000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_779 : solanaos_ptokenIs.getD 779 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_780 : solanaos_ptokenIs.getD 780 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_781 : solanaos_ptokenIs.getD 781 .bad = .lddw 0 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_782 : solanaos_ptokenIs.getD 782 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_783 : solanaos_ptokenIs.getD 783 .bad = .exit := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_784 : solanaos_ptokenIs.getD 784 .bad = .jmp true 0x30 2 (.imm 0x2) 788 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_785 : solanaos_ptokenIs.getD 785 .bad = .lddw 1 0x300000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_786 : solanaos_ptokenIs.getD 786 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_787 : solanaos_ptokenIs.getD 787 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_788 : solanaos_ptokenIs.getD 788 .bad = .load 1 2 1 0x9 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_789 : solanaos_ptokenIs.getD 789 .bad = .jmp true 0x50 2 (.imm 0x0) 793 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_790 : solanaos_ptokenIs.getD 790 .bad = .lddw 1 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_791 : solanaos_ptokenIs.getD 791 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_792 : solanaos_ptokenIs.getD 792 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_793 : solanaos_ptokenIs.getD 793 .bad = .load 1 2 1 0xa := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_794 : solanaos_ptokenIs.getD 794 .bad = .jmp true 0x50 2 (.imm 0x0) 798 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_795 : solanaos_ptokenIs.getD 795 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_796 : solanaos_ptokenIs.getD 796 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_797 : solanaos_ptokenIs.getD 797 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_798 : solanaos_ptokenIs.getD 798 .bad = .load 1 2 4 0x1 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_799 : solanaos_ptokenIs.getD 799 .bad = .jmp true 0x50 2 (.imm 0x0) 803 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_800 : solanaos_ptokenIs.getD 800 .bad = .lddw 1 0x800000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_801 : solanaos_ptokenIs.getD 801 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_802 : solanaos_ptokenIs.getD 802 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_803 : solanaos_ptokenIs.getD 803 .bad = .load 8 2 1 0x30 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_804 : solanaos_ptokenIs.getD 804 .bad = .load 8 3 7 0x0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_805 : solanaos_ptokenIs.getD 805 .bad = .load 8 8 1 0x38 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_806 : solanaos_ptokenIs.getD 806 .bad = .load 8 9 7 0x8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_807 : solanaos_ptokenIs.getD 807 .bad = .load 8 0 1 0x40 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_808 : solanaos_ptokenIs.getD 808 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_809 : solanaos_ptokenIs.getD 809 .bad = .load 8 0 7 0x10 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_810 : solanaos_ptokenIs.getD 810 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_811 : solanaos_ptokenIs.getD 811 .bad = .load 8 0 1 0x48 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_812 : solanaos_ptokenIs.getD 812 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_813 : solanaos_ptokenIs.getD 813 .bad = .load 8 7 7 0x18 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_814 : solanaos_ptokenIs.getD 814 .bad = .alu true 0xa0 2 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_815 : solanaos_ptokenIs.getD 815 .bad = .alu true 0xa0 8 (.reg 9) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_816 : solanaos_ptokenIs.getD 816 .bad = .alu true 0x40 2 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_817 : solanaos_ptokenIs.getD 817 .bad = .load 8 3 10 0xffffffffffffffc8 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_818 : solanaos_ptokenIs.getD 818 .bad = .load 8 5 10 0xffffffffffffffe0 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_819 : solanaos_ptokenIs.getD 819 .bad = .alu true 0xa0 3 (.reg 5) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_820 : solanaos_ptokenIs.getD 820 .bad = .alu true 0xa0 7 (.reg 0) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_821 : solanaos_ptokenIs.getD 821 .bad = .alu true 0x40 3 (.reg 7) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_822 : solanaos_ptokenIs.getD 822 .bad = .alu true 0x40 2 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_823 : solanaos_ptokenIs.getD 823 .bad = .jmp true 0x50 2 (.imm 0x0) 853 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_824 : solanaos_ptokenIs.getD 824 .bad = .load 8 2 1 0x58 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_825 : solanaos_ptokenIs.getD 825 .bad = .jmp true 0x10 2 (.imm 0x30) 829 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_826 : solanaos_ptokenIs.getD 826 .bad = .lddw 1 0x400000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_827 : solanaos_ptokenIs.getD 827 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_828 : solanaos_ptokenIs.getD 828 .bad = .ja 856 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_829 : solanaos_ptokenIs.getD 829 .bad = .load 8 2 1 0x60 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_830 : solanaos_ptokenIs.getD 830 .bad = .load 8 3 1 0x68 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_831 : solanaos_ptokenIs.getD 831 .bad = .load 8 7 1 0x70 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_832 : solanaos_ptokenIs.getD 832 .bad = .load 8 8 1 0x78 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_833 : solanaos_ptokenIs.getD 833 .bad = .alu true 0x40 2 (.reg 3) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_834 : solanaos_ptokenIs.getD 834 .bad = .alu true 0x40 7 (.reg 8) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_835 : solanaos_ptokenIs.getD 835 .bad = .alu true 0x40 2 (.reg 7) := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_836 : solanaos_ptokenIs.getD 836 .bad = .jmp true 0x10 2 (.imm 0x0) 840 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_837 : solanaos_ptokenIs.getD 837 .bad = .lddw 0 0x900000000 := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_838 : solanaos_ptokenIs.getD 838 .bad = .bad := by decide +kernel
@[simp high] theorem solanaos_ptokenIs_839 : solanaos_ptokenIs.getD 839 .bad = .exit := by decide +kernel

end Spec.Built
