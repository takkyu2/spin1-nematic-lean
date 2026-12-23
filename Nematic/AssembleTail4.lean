module

public import Nematic.AtlasTail
public import Nematic.FastRows

/-!
# Reconstruction of the tail rows 572 through 714
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Nematic


namespace Tile.Patches.Tail
set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem assemble572 : Code.test atlas 4 (frame.build tiles) book 572 2 = true :=
  by decide +kernel
theorem assemble574 : Code.test atlas 4 (frame.build tiles) book 574 2 = true :=
  by decide +kernel
theorem assemble576 : Code.test atlas 4 (frame.build tiles) book 576 2 = true :=
  by decide +kernel
theorem assemble578 : Code.test atlas 4 (frame.build tiles) book 578 2 = true :=
  by decide +kernel
theorem assemble580 : Code.test atlas 4 (frame.build tiles) book 580 2 = true :=
  by decide +kernel
theorem assemble582 : Code.test atlas 4 (frame.build tiles) book 582 2 = true :=
  by decide +kernel
theorem assemble584 : Code.test atlas 4 (frame.build tiles) book 584 2 = true :=
  by decide +kernel
theorem assemble586 : Code.test atlas 4 (frame.build tiles) book 586 2 = true :=
  by decide +kernel
theorem assemble588 : Code.test atlas 4 (frame.build tiles) book 588 2 = true :=
  by decide +kernel
theorem assemble590 : Code.test atlas 4 (frame.build tiles) book 590 2 = true :=
  by decide +kernel
theorem assemble592 : Code.test atlas 4 (frame.build tiles) book 592 2 = true :=
  by decide +kernel
theorem assemble594 : Code.test atlas 4 (frame.build tiles) book 594 2 = true :=
  by decide +kernel
theorem assemble596 : Code.test atlas 4 (frame.build tiles) book 596 2 = true :=
  by decide +kernel
theorem assemble598 : Code.test atlas 4 (frame.build tiles) book 598 2 = true :=
  by decide +kernel
theorem assemble600 : Code.test atlas 4 (frame.build tiles) book 600 2 = true :=
  by decide +kernel
theorem assemble602 : Code.test atlas 4 (frame.build tiles) book 602 2 = true :=
  by decide +kernel
theorem assemble604 : Code.test atlas 4 (frame.build tiles) book 604 2 = true :=
  by decide +kernel
theorem assemble606 : Code.test atlas 4 (frame.build tiles) book 606 2 = true :=
  by decide +kernel
theorem assemble608 : Code.test atlas 4 (frame.build tiles) book 608 2 = true :=
  by decide +kernel
theorem assemble610 : Code.test atlas 4 (frame.build tiles) book 610 2 = true :=
  by decide +kernel
theorem assemble612 : Code.test atlas 4 (frame.build tiles) book 612 2 = true :=
  by decide +kernel
theorem assemble614 : Code.test atlas 4 (frame.build tiles) book 614 2 = true :=
  by decide +kernel
theorem assemble616 : Code.test atlas 4 (frame.build tiles) book 616 2 = true :=
  by decide +kernel
theorem assemble618 : Code.test atlas 4 (frame.build tiles) book 618 2 = true :=
  by decide +kernel
theorem assemble620 : Code.test atlas 4 (frame.build tiles) book 620 2 = true :=
  by decide +kernel
theorem assemble622 : Code.test atlas 4 (frame.build tiles) book 622 2 = true :=
  by decide +kernel
theorem assemble624 : Code.test atlas 4 (frame.build tiles) book 624 2 = true :=
  by decide +kernel
theorem assemble626 : Code.test atlas 4 (frame.build tiles) book 626 2 = true :=
  by decide +kernel
theorem assemble628 : Code.test atlas 4 (frame.build tiles) book 628 2 = true :=
  by decide +kernel
theorem assemble630 : Code.test atlas 4 (frame.build tiles) book 630 2 = true :=
  by decide +kernel
theorem assemble632 : Code.test atlas 4 (frame.build tiles) book 632 2 = true :=
  by decide +kernel
theorem assemble634 : Code.test atlas 4 (frame.build tiles) book 634 2 = true :=
  by decide +kernel
theorem assemble636 : Code.test atlas 4 (frame.build tiles) book 636 2 = true :=
  by decide +kernel
theorem assemble638 : Code.test atlas 4 (frame.build tiles) book 638 2 = true :=
  by decide +kernel
theorem assemble640 : Code.test atlas 4 (frame.build tiles) book 640 2 = true :=
  by decide +kernel
theorem assemble642 : Code.test atlas 4 (frame.build tiles) book 642 2 = true :=
  by decide +kernel
theorem assemble644 : Code.test atlas 4 (frame.build tiles) book 644 2 = true :=
  by decide +kernel
theorem assemble646 : Code.test atlas 4 (frame.build tiles) book 646 2 = true :=
  by decide +kernel
theorem assemble648 : Code.test atlas 4 (frame.build tiles) book 648 2 = true :=
  by decide +kernel
theorem assemble650 : Code.test atlas 4 (frame.build tiles) book 650 2 = true :=
  by decide +kernel
theorem assemble652 : Code.test atlas 4 (frame.build tiles) book 652 2 = true :=
  by decide +kernel
theorem assemble654 : Code.test atlas 4 (frame.build tiles) book 654 2 = true :=
  by decide +kernel
theorem assemble656 : Code.test atlas 4 (frame.build tiles) book 656 2 = true :=
  by decide +kernel
theorem assemble658 : Code.test atlas 4 (frame.build tiles) book 658 2 = true :=
  by decide +kernel
theorem assemble660 : Code.test atlas 4 (frame.build tiles) book 660 2 = true :=
  by decide +kernel
theorem assemble662 : Code.test atlas 4 (frame.build tiles) book 662 2 = true :=
  by decide +kernel
theorem assemble664 : Code.test atlas 4 (frame.build tiles) book 664 2 = true :=
  by decide +kernel
theorem assemble666 : Code.test atlas 4 (frame.build tiles) book 666 2 = true :=
  by decide +kernel
theorem assemble668 : Code.test atlas 4 (frame.build tiles) book 668 2 = true :=
  by decide +kernel
theorem assemble670 : Code.test atlas 4 (frame.build tiles) book 670 2 = true :=
  by decide +kernel
theorem assemble672 : Code.test atlas 4 (frame.build tiles) book 672 2 = true :=
  by decide +kernel
theorem assemble674 : Code.test atlas 4 (frame.build tiles) book 674 2 = true :=
  by decide +kernel
theorem assemble676 : Code.test atlas 4 (frame.build tiles) book 676 2 = true :=
  by decide +kernel
theorem assemble678 : Code.test atlas 4 (frame.build tiles) book 678 2 = true :=
  by decide +kernel
theorem assemble680 : Code.test atlas 4 (frame.build tiles) book 680 2 = true :=
  by decide +kernel
theorem assemble682 : Code.test atlas 4 (frame.build tiles) book 682 2 = true :=
  by decide +kernel
theorem assemble684 : Code.test atlas 4 (frame.build tiles) book 684 2 = true :=
  by decide +kernel
theorem assemble686 : Code.test atlas 4 (frame.build tiles) book 686 2 = true :=
  by decide +kernel
theorem assemble688 : Code.test atlas 4 (frame.build tiles) book 688 2 = true :=
  by decide +kernel
theorem assemble690 : Code.test atlas 4 (frame.build tiles) book 690 2 = true :=
  by decide +kernel
theorem assemble692 : Code.test atlas 4 (frame.build tiles) book 692 2 = true :=
  by decide +kernel
theorem assemble694 : Code.test atlas 4 (frame.build tiles) book 694 2 = true :=
  by decide +kernel
theorem assemble696 : Code.test atlas 4 (frame.build tiles) book 696 2 = true :=
  by decide +kernel
theorem assemble698 : Code.test atlas 4 (frame.build tiles) book 698 2 = true :=
  by decide +kernel
theorem assemble700 : Code.test atlas 4 (frame.build tiles) book 700 2 = true :=
  by decide +kernel
theorem assemble702 : Code.test atlas 4 (frame.build tiles) book 702 2 = true :=
  by decide +kernel
theorem assemble704 : Code.test atlas 4 (frame.build tiles) book 704 2 = true :=
  by decide +kernel
theorem assemble706 : Code.test atlas 4 (frame.build tiles) book 706 2 = true :=
  by decide +kernel
theorem assemble708 : Code.test atlas 4 (frame.build tiles) book 708 2 = true :=
  by decide +kernel
theorem assemble710 : Code.test atlas 4 (frame.build tiles) book 710 2 = true :=
  by decide +kernel
theorem assemble712 : Code.test atlas 4 (frame.build tiles) book 712 2 = true :=
  by decide +kernel
theorem assemble714 : Code.test atlas 4 (frame.build tiles) book 714 1 = true :=
  by decide +kernel

theorem block4 : Code.Part atlas 4 (frame.build tiles) book 572 715 :=
  (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble572)
    (Code.certify assemble574)) (Code.parts
    (Code.certify assemble576)
    (Code.certify assemble578))) (Code.parts (Code.parts
    (Code.certify assemble580)
    (Code.certify assemble582)) (Code.parts
    (Code.certify assemble584) (Code.parts
    (Code.certify assemble586)
    (Code.certify assemble588))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble590)
    (Code.certify assemble592)) (Code.parts
    (Code.certify assemble594)
    (Code.certify assemble596))) (Code.parts (Code.parts
    (Code.certify assemble598)
    (Code.certify assemble600)) (Code.parts
    (Code.certify assemble602) (Code.parts
    (Code.certify assemble604)
    (Code.certify assemble606)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble608)
    (Code.certify assemble610)) (Code.parts
    (Code.certify assemble612)
    (Code.certify assemble614))) (Code.parts (Code.parts
    (Code.certify assemble616)
    (Code.certify assemble618)) (Code.parts
    (Code.certify assemble620) (Code.parts
    (Code.certify assemble622)
    (Code.certify assemble624))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble626)
    (Code.certify assemble628)) (Code.parts
    (Code.certify assemble630)
    (Code.certify assemble632))) (Code.parts (Code.parts
    (Code.certify assemble634)
    (Code.certify assemble636)) (Code.parts
    (Code.certify assemble638) (Code.parts
    (Code.certify assemble640)
    (Code.certify assemble642))))))) (Code.parts (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble644)
    (Code.certify assemble646)) (Code.parts
    (Code.certify assemble648)
    (Code.certify assemble650))) (Code.parts (Code.parts
    (Code.certify assemble652)
    (Code.certify assemble654)) (Code.parts
    (Code.certify assemble656) (Code.parts
    (Code.certify assemble658)
    (Code.certify assemble660))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble662)
    (Code.certify assemble664)) (Code.parts
    (Code.certify assemble666)
    (Code.certify assemble668))) (Code.parts (Code.parts
    (Code.certify assemble670)
    (Code.certify assemble672)) (Code.parts
    (Code.certify assemble674) (Code.parts
    (Code.certify assemble676)
    (Code.certify assemble678)))))) (Code.parts (Code.parts (Code.parts (Code.parts
    (Code.certify assemble680)
    (Code.certify assemble682)) (Code.parts
    (Code.certify assemble684)
    (Code.certify assemble686))) (Code.parts (Code.parts
    (Code.certify assemble688)
    (Code.certify assemble690)) (Code.parts
    (Code.certify assemble692) (Code.parts
    (Code.certify assemble694)
    (Code.certify assemble696))))) (Code.parts (Code.parts (Code.parts
    (Code.certify assemble698)
    (Code.certify assemble700)) (Code.parts
    (Code.certify assemble702)
    (Code.certify assemble704))) (Code.parts (Code.parts
    (Code.certify assemble706)
    (Code.certify assemble708)) (Code.parts
    (Code.certify assemble710) (Code.parts
    (Code.certify assemble712)
    (Code.certify assemble714))))))))

end Tile.Patches.Tail
end Nematic
