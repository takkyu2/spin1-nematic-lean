module

public import Nematic.DataSquarePage5
public import Nematic.GramRegions

/-! Integer Gram checks for square in sector 5. -/

@[expose] public section
namespace Nematic.Gram.Catalog.SquarePage5

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 433 squarePage5 = true := by decide +kernel

theorem t0 : cornerOK 433 30361920000000 squarePage5 0 43 = true := by decide +kernel

theorem t1 : cornerOK 433 30361920000000 squarePage5 43 43 = true := by decide +kernel
theorem h1_0 : bandOK 433 30361920000000 squarePage5 43 43 0 43 = true :=
  by decide +kernel

theorem t2 : cornerOK 433 30361920000000 squarePage5 86 43 = true := by decide +kernel
theorem h2_0 : bandOK 433 30361920000000 squarePage5 86 43 0 43 = true :=
  by decide +kernel
theorem h2_1 : bandOK 433 30361920000000 squarePage5 86 43 43 43 = true :=
  by decide +kernel

theorem t3 : cornerOK 433 30361920000000 squarePage5 129 44 = true := by decide +kernel
theorem h3_0 : bandOK 433 30361920000000 squarePage5 129 44 0 43 = true :=
  by decide +kernel
theorem h3_1 : bandOK 433 30361920000000 squarePage5 129 44 43 43 = true :=
  by decide +kernel
theorem h3_2 : bandOK 433 30361920000000 squarePage5 129 44 86 43 = true :=
  by decide +kernel

theorem t4 : cornerOK 433 30361920000000 squarePage5 173 43 = true := by decide +kernel
theorem h4_0 : bandOK 433 30361920000000 squarePage5 173 43 0 43 = true :=
  by decide +kernel
theorem h4_1 : bandOK 433 30361920000000 squarePage5 173 43 43 43 = true :=
  by decide +kernel
theorem h4_2 : bandOK 433 30361920000000 squarePage5 173 43 86 43 = true :=
  by decide +kernel
theorem h4_3 : bandOK 433 30361920000000 squarePage5 173 43 129 44 = true :=
  by decide +kernel

theorem t5 : cornerOK 433 30361920000000 squarePage5 216 43 = true := by decide +kernel
theorem h5_0 : bandOK 433 30361920000000 squarePage5 216 43 0 43 = true :=
  by decide +kernel
theorem h5_1 : bandOK 433 30361920000000 squarePage5 216 43 43 43 = true :=
  by decide +kernel
theorem h5_2 : bandOK 433 30361920000000 squarePage5 216 43 86 43 = true :=
  by decide +kernel
theorem h5_3 : bandOK 433 30361920000000 squarePage5 216 43 129 44 = true :=
  by decide +kernel
theorem h5_4 : bandOK 433 30361920000000 squarePage5 216 43 173 43 = true :=
  by decide +kernel

theorem t6 : cornerOK 433 30361920000000 squarePage5 259 44 = true := by decide +kernel
theorem h6_0 : bandOK 433 30361920000000 squarePage5 259 44 0 43 = true :=
  by decide +kernel
theorem h6_1 : bandOK 433 30361920000000 squarePage5 259 44 43 43 = true :=
  by decide +kernel
theorem h6_2 : bandOK 433 30361920000000 squarePage5 259 44 86 43 = true :=
  by decide +kernel
theorem h6_3 : bandOK 433 30361920000000 squarePage5 259 44 129 44 = true :=
  by decide +kernel
theorem h6_4 : bandOK 433 30361920000000 squarePage5 259 44 173 43 = true :=
  by decide +kernel
theorem h6_5 : bandOK 433 30361920000000 squarePage5 259 44 216 43 = true :=
  by decide +kernel

theorem t7 : cornerOK 433 30361920000000 squarePage5 303 43 = true := by decide +kernel
theorem h7_0 : bandOK 433 30361920000000 squarePage5 303 43 0 43 = true :=
  by decide +kernel
theorem h7_1 : bandOK 433 30361920000000 squarePage5 303 43 43 43 = true :=
  by decide +kernel
theorem h7_2 : bandOK 433 30361920000000 squarePage5 303 43 86 43 = true :=
  by decide +kernel
theorem h7_3 : bandOK 433 30361920000000 squarePage5 303 43 129 44 = true :=
  by decide +kernel
theorem h7_4 : bandOK 433 30361920000000 squarePage5 303 43 173 43 = true :=
  by decide +kernel
theorem h7_5 : bandOK 433 30361920000000 squarePage5 303 43 216 43 = true :=
  by decide +kernel
theorem h7_6 : bandOK 433 30361920000000 squarePage5 303 43 259 44 = true :=
  by decide +kernel

theorem t8 : cornerOK 433 30361920000000 squarePage5 346 43 = true := by decide +kernel
theorem h8_0 : bandOK 433 30361920000000 squarePage5 346 43 0 43 = true :=
  by decide +kernel
theorem h8_1 : bandOK 433 30361920000000 squarePage5 346 43 43 43 = true :=
  by decide +kernel
theorem h8_2 : bandOK 433 30361920000000 squarePage5 346 43 86 43 = true :=
  by decide +kernel
theorem h8_3 : bandOK 433 30361920000000 squarePage5 346 43 129 44 = true :=
  by decide +kernel
theorem h8_4 : bandOK 433 30361920000000 squarePage5 346 43 173 43 = true :=
  by decide +kernel
theorem h8_5 : bandOK 433 30361920000000 squarePage5 346 43 216 43 = true :=
  by decide +kernel
theorem h8_6 : bandOK 433 30361920000000 squarePage5 346 43 259 44 = true :=
  by decide +kernel
theorem h8_7 : bandOK 433 30361920000000 squarePage5 346 43 303 43 = true :=
  by decide +kernel

theorem t9 : cornerOK 433 30361920000000 squarePage5 389 44 = true := by decide +kernel
theorem h9_0 : bandOK 433 30361920000000 squarePage5 389 44 0 43 = true :=
  by decide +kernel
theorem h9_1 : bandOK 433 30361920000000 squarePage5 389 44 43 43 = true :=
  by decide +kernel
theorem h9_2 : bandOK 433 30361920000000 squarePage5 389 44 86 43 = true :=
  by decide +kernel
theorem h9_3 : bandOK 433 30361920000000 squarePage5 389 44 129 44 = true :=
  by decide +kernel
theorem h9_4 : bandOK 433 30361920000000 squarePage5 389 44 173 43 = true :=
  by decide +kernel
theorem h9_5 : bandOK 433 30361920000000 squarePage5 389 44 216 43 = true :=
  by decide +kernel
theorem h9_6 : bandOK 433 30361920000000 squarePage5 389 44 259 44 = true :=
  by decide +kernel
theorem h9_7 : bandOK 433 30361920000000 squarePage5 389 44 303 43 = true :=
  by decide +kernel
theorem h9_8 : bandOK 433 30361920000000 squarePage5 389 44 346 43 = true :=
  by decide +kernel

theorem end0 : Corner 433 30361920000000 squarePage5 0 43 :=
  tri t0

theorem end1 : Corner 433 30361920000000 squarePage5 0 86 :=
  join end0 (tri t1)
    (rect h1_0)

theorem end2 : Corner 433 30361920000000 squarePage5 0 129 :=
  join end1 (tri t2)
    (beside (rect h2_0) (rect h2_1))

theorem end3 : Corner 433 30361920000000 squarePage5 0 173 :=
  join end2 (tri t3)
    (beside (rect h3_0) (beside (rect h3_1) (rect h3_2)))

theorem end4 : Corner 433 30361920000000 squarePage5 0 216 :=
  join end3 (tri t4)
    (beside (beside (rect h4_0) (rect h4_1)) (beside (rect h4_2) (rect h4_3)))

theorem end5 : Corner 433 30361920000000 squarePage5 0 259 :=
  join end4 (tri t5)
    (beside (beside (rect h5_0) (rect h5_1)) (beside (rect h5_2) (beside (rect h5_3) (rect h5_4))))

theorem end6 : Corner 433 30361920000000 squarePage5 0 303 :=
  join end5 (tri t6)
    (beside (beside (rect h6_0) (beside (rect h6_1) (rect h6_2))) (beside (rect h6_3) (beside (rect h6_4) (rect h6_5))))

theorem end7 : Corner 433 30361920000000 squarePage5 0 346 :=
  join end6 (tri t7)
    (beside (beside (rect h7_0) (beside (rect h7_1) (rect h7_2))) (beside (beside (rect h7_3) (rect h7_4)) (beside (rect h7_5) (rect h7_6))))

theorem end8 : Corner 433 30361920000000 squarePage5 0 389 :=
  join end7 (tri t8)
    (beside (beside (beside (rect h8_0) (rect h8_1)) (beside (rect h8_2) (rect h8_3))) (beside (beside (rect h8_4) (rect h8_5)) (beside (rect h8_6) (rect h8_7))))

theorem end9 : Corner 433 30361920000000 squarePage5 0 433 :=
  join end8 (tri t9)
    (beside (beside (beside (rect h9_0) (rect h9_1)) (beside (rect h9_2) (rect h9_3))) (beside (beside (rect h9_4) (rect h9_5)) (beside (rect h9_6) (beside (rect h9_7) (rect h9_8)))))

theorem positive : ValidRows 433 30361920000000 squarePage5 :=
  ⟨by decide,mass_ok,end9⟩

end Nematic.Gram.Catalog.SquarePage5
