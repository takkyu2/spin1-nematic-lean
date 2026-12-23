module

public import Nematic.AtlasTail
public import Nematic.FastRows

/-!
# Reconstruction of the tail rows 715 through 857
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble715 : Code.test atlas 4 (frame.build tiles) book 715 2 = true :=
  by decide +kernel
theorem assemble717 : Code.test atlas 4 (frame.build tiles) book 717 2 = true :=
  by decide +kernel
theorem assemble719 : Code.test atlas 4 (frame.build tiles) book 719 2 = true :=
  by decide +kernel
theorem assemble721 : Code.test atlas 4 (frame.build tiles) book 721 2 = true :=
  by decide +kernel
theorem assemble723 : Code.test atlas 4 (frame.build tiles) book 723 2 = true :=
  by decide +kernel
theorem assemble725 : Code.test atlas 4 (frame.build tiles) book 725 2 = true :=
  by decide +kernel
theorem assemble727 : Code.test atlas 4 (frame.build tiles) book 727 2 = true :=
  by decide +kernel
theorem assemble729 : Code.test atlas 4 (frame.build tiles) book 729 2 = true :=
  by decide +kernel
theorem assemble731 : Code.test atlas 4 (frame.build tiles) book 731 2 = true :=
  by decide +kernel
theorem assemble733 : Code.test atlas 4 (frame.build tiles) book 733 2 = true :=
  by decide +kernel
theorem assemble735 : Code.test atlas 4 (frame.build tiles) book 735 2 = true :=
  by decide +kernel
theorem assemble737 : Code.test atlas 4 (frame.build tiles) book 737 2 = true :=
  by decide +kernel
theorem assemble739 : Code.test atlas 4 (frame.build tiles) book 739 2 = true :=
  by decide +kernel
theorem assemble741 : Code.test atlas 4 (frame.build tiles) book 741 2 = true :=
  by decide +kernel
theorem assemble743 : Code.test atlas 4 (frame.build tiles) book 743 2 = true :=
  by decide +kernel
theorem assemble745 : Code.test atlas 4 (frame.build tiles) book 745 2 = true :=
  by decide +kernel
theorem assemble747 : Code.test atlas 4 (frame.build tiles) book 747 2 = true :=
  by decide +kernel
theorem assemble749 : Code.test atlas 4 (frame.build tiles) book 749 2 = true :=
  by decide +kernel
theorem assemble751 : Code.test atlas 4 (frame.build tiles) book 751 2 = true :=
  by decide +kernel
theorem assemble753 : Code.test atlas 4 (frame.build tiles) book 753 2 = true :=
  by decide +kernel
theorem assemble755 : Code.test atlas 4 (frame.build tiles) book 755 2 = true :=
  by decide +kernel
theorem assemble757 : Code.test atlas 4 (frame.build tiles) book 757 2 = true :=
  by decide +kernel
theorem assemble759 : Code.test atlas 4 (frame.build tiles) book 759 2 = true :=
  by decide +kernel
theorem assemble761 : Code.test atlas 4 (frame.build tiles) book 761 2 = true :=
  by decide +kernel
theorem assemble763 : Code.test atlas 4 (frame.build tiles) book 763 2 = true :=
  by decide +kernel
theorem assemble765 : Code.test atlas 4 (frame.build tiles) book 765 2 = true :=
  by decide +kernel
theorem assemble767 : Code.test atlas 4 (frame.build tiles) book 767 2 = true :=
  by decide +kernel
theorem assemble769 : Code.test atlas 4 (frame.build tiles) book 769 2 = true :=
  by decide +kernel
theorem assemble771 : Code.test atlas 4 (frame.build tiles) book 771 2 = true :=
  by decide +kernel
theorem assemble773 : Code.test atlas 4 (frame.build tiles) book 773 2 = true :=
  by decide +kernel
theorem assemble775 : Code.test atlas 4 (frame.build tiles) book 775 2 = true :=
  by decide +kernel
theorem assemble777 : Code.test atlas 4 (frame.build tiles) book 777 2 = true :=
  by decide +kernel
theorem assemble779 : Code.test atlas 4 (frame.build tiles) book 779 2 = true :=
  by decide +kernel
theorem assemble781 : Code.test atlas 4 (frame.build tiles) book 781 2 = true :=
  by decide +kernel
theorem assemble783 : Code.test atlas 4 (frame.build tiles) book 783 2 = true :=
  by decide +kernel
theorem assemble785 : Code.test atlas 4 (frame.build tiles) book 785 2 = true :=
  by decide +kernel
theorem assemble787 : Code.test atlas 4 (frame.build tiles) book 787 2 = true :=
  by decide +kernel
theorem assemble789 : Code.test atlas 4 (frame.build tiles) book 789 2 = true :=
  by decide +kernel
theorem assemble791 : Code.test atlas 4 (frame.build tiles) book 791 2 = true :=
  by decide +kernel
theorem assemble793 : Code.test atlas 4 (frame.build tiles) book 793 2 = true :=
  by decide +kernel
theorem assemble795 : Code.test atlas 4 (frame.build tiles) book 795 2 = true :=
  by decide +kernel
theorem assemble797 : Code.test atlas 4 (frame.build tiles) book 797 2 = true :=
  by decide +kernel
theorem assemble799 : Code.test atlas 4 (frame.build tiles) book 799 2 = true :=
  by decide +kernel
theorem assemble801 : Code.test atlas 4 (frame.build tiles) book 801 2 = true :=
  by decide +kernel
theorem assemble803 : Code.test atlas 4 (frame.build tiles) book 803 2 = true :=
  by decide +kernel
theorem assemble805 : Code.test atlas 4 (frame.build tiles) book 805 2 = true :=
  by decide +kernel
theorem assemble807 : Code.test atlas 4 (frame.build tiles) book 807 2 = true :=
  by decide +kernel
theorem assemble809 : Code.test atlas 4 (frame.build tiles) book 809 2 = true :=
  by decide +kernel
theorem assemble811 : Code.test atlas 4 (frame.build tiles) book 811 2 = true :=
  by decide +kernel
theorem assemble813 : Code.test atlas 4 (frame.build tiles) book 813 2 = true :=
  by decide +kernel
theorem assemble815 : Code.test atlas 4 (frame.build tiles) book 815 2 = true :=
  by decide +kernel
theorem assemble817 : Code.test atlas 4 (frame.build tiles) book 817 2 = true :=
  by decide +kernel
theorem assemble819 : Code.test atlas 4 (frame.build tiles) book 819 2 = true :=
  by decide +kernel
theorem assemble821 : Code.test atlas 4 (frame.build tiles) book 821 2 = true :=
  by decide +kernel
theorem assemble823 : Code.test atlas 4 (frame.build tiles) book 823 2 = true :=
  by decide +kernel
theorem assemble825 : Code.test atlas 4 (frame.build tiles) book 825 2 = true :=
  by decide +kernel
theorem assemble827 : Code.test atlas 4 (frame.build tiles) book 827 2 = true :=
  by decide +kernel
theorem assemble829 : Code.test atlas 4 (frame.build tiles) book 829 2 = true :=
  by decide +kernel
theorem assemble831 : Code.test atlas 4 (frame.build tiles) book 831 2 = true :=
  by decide +kernel
theorem assemble833 : Code.test atlas 4 (frame.build tiles) book 833 2 = true :=
  by decide +kernel
theorem assemble835 : Code.test atlas 4 (frame.build tiles) book 835 2 = true :=
  by decide +kernel
theorem assemble837 : Code.test atlas 4 (frame.build tiles) book 837 2 = true :=
  by decide +kernel
theorem assemble839 : Code.test atlas 4 (frame.build tiles) book 839 2 = true :=
  by decide +kernel
theorem assemble841 : Code.test atlas 4 (frame.build tiles) book 841 2 = true :=
  by decide +kernel
theorem assemble843 : Code.test atlas 4 (frame.build tiles) book 843 2 = true :=
  by decide +kernel
theorem assemble845 : Code.test atlas 4 (frame.build tiles) book 845 2 = true :=
  by decide +kernel
theorem assemble847 : Code.test atlas 4 (frame.build tiles) book 847 2 = true :=
  by decide +kernel
theorem assemble849 : Code.test atlas 4 (frame.build tiles) book 849 2 = true :=
  by decide +kernel
theorem assemble851 : Code.test atlas 4 (frame.build tiles) book 851 2 = true :=
  by decide +kernel
theorem assemble853 : Code.test atlas 4 (frame.build tiles) book 853 2 = true :=
  by decide +kernel
theorem assemble855 : Code.test atlas 4 (frame.build tiles) book 855 2 = true :=
  by decide +kernel
theorem assemble857 : Code.test atlas 4 (frame.build tiles) book 857 1 = true :=
  by decide +kernel

theorem block5 : Code.Part atlas 4 (frame.build tiles) book 715 858 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble715)
    (Code.certify assemble717)) (Code.parts
    (Code.certify assemble719)
    (Code.certify assemble721))) (Code.parts (Code.parts
    (Code.certify assemble723)
    (Code.certify assemble725)) (Code.parts
    (Code.certify assemble727) (Code.parts
    (Code.certify assemble729)
    (Code.certify assemble731))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble733)
    (Code.certify assemble735)) (Code.parts
    (Code.certify assemble737)
    (Code.certify assemble739))) (Code.parts (Code.parts
    (Code.certify assemble741)
    (Code.certify assemble743)) (Code.parts
    (Code.certify assemble745) (Code.parts
    (Code.certify assemble747)
    (Code.certify assemble749)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble751)
    (Code.certify assemble753)) (Code.parts
    (Code.certify assemble755)
    (Code.certify assemble757))) (Code.parts (Code.parts
    (Code.certify assemble759)
    (Code.certify assemble761)) (Code.parts
    (Code.certify assemble763) (Code.parts
    (Code.certify assemble765)
    (Code.certify assemble767))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble769)
    (Code.certify assemble771)) (Code.parts
    (Code.certify assemble773)
    (Code.certify assemble775))) (Code.parts (Code.parts
    (Code.certify assemble777)
    (Code.certify assemble779)) (Code.parts
    (Code.certify assemble781) (Code.parts
    (Code.certify assemble783)
    (Code.certify assemble785))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble787)
    (Code.certify assemble789)) (Code.parts
    (Code.certify assemble791)
    (Code.certify assemble793))) (Code.parts (Code.parts
    (Code.certify assemble795)
    (Code.certify assemble797)) (Code.parts
    (Code.certify assemble799) (Code.parts
    (Code.certify assemble801)
    (Code.certify assemble803))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble805)
    (Code.certify assemble807)) (Code.parts
    (Code.certify assemble809)
    (Code.certify assemble811))) (Code.parts (Code.parts
    (Code.certify assemble813)
    (Code.certify assemble815)) (Code.parts
    (Code.certify assemble817) (Code.parts
    (Code.certify assemble819)
    (Code.certify assemble821)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble823)
    (Code.certify assemble825)) (Code.parts
    (Code.certify assemble827)
    (Code.certify assemble829))) (Code.parts (Code.parts
    (Code.certify assemble831)
    (Code.certify assemble833)) (Code.parts
    (Code.certify assemble835) (Code.parts
    (Code.certify assemble837)
    (Code.certify assemble839))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble841)
    (Code.certify assemble843)) (Code.parts
    (Code.certify assemble845)
    (Code.certify assemble847))) (Code.parts (Code.parts
    (Code.certify assemble849)
    (Code.certify assemble851)) (Code.parts
    (Code.certify assemble853) (Code.parts
    (Code.certify assemble855)
    (Code.certify assemble857))))))))

end Tile.Patches.Tail
end Nematic
