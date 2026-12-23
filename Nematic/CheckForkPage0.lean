module

public import Nematic.DataForkPage0
public import Nematic.GramRegions

/-! Integer Gram checks for fork in sector 0. -/

@[expose] public section
namespace Nematic.Gram.Catalog.ForkPage0

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 454 forkPage0 = true := by decide +kernel

theorem t0 : cornerOK 454 93111840000000 forkPage0 0 45 = true := by decide +kernel

theorem t1 : cornerOK 454 93111840000000 forkPage0 45 45 = true := by decide +kernel
theorem h1_0 : bandOK 454 93111840000000 forkPage0 45 45 0 45 = true :=
  by decide +kernel

theorem t2 : cornerOK 454 93111840000000 forkPage0 90 46 = true := by decide +kernel
theorem h2_0 : bandOK 454 93111840000000 forkPage0 90 46 0 45 = true :=
  by decide +kernel
theorem h2_1 : bandOK 454 93111840000000 forkPage0 90 46 45 45 = true :=
  by decide +kernel

theorem t3 : cornerOK 454 93111840000000 forkPage0 136 45 = true := by decide +kernel
theorem h3_0 : bandOK 454 93111840000000 forkPage0 136 45 0 45 = true :=
  by decide +kernel
theorem h3_1 : bandOK 454 93111840000000 forkPage0 136 45 45 45 = true :=
  by decide +kernel
theorem h3_2 : bandOK 454 93111840000000 forkPage0 136 45 90 46 = true :=
  by decide +kernel

theorem t4 : cornerOK 454 93111840000000 forkPage0 181 46 = true := by decide +kernel
theorem h4_0 : bandOK 454 93111840000000 forkPage0 181 46 0 45 = true :=
  by decide +kernel
theorem h4_1 : bandOK 454 93111840000000 forkPage0 181 46 45 45 = true :=
  by decide +kernel
theorem h4_2 : bandOK 454 93111840000000 forkPage0 181 46 90 46 = true :=
  by decide +kernel
theorem h4_3 : bandOK 454 93111840000000 forkPage0 181 46 136 45 = true :=
  by decide +kernel

theorem t5 : cornerOK 454 93111840000000 forkPage0 227 45 = true := by decide +kernel
theorem h5_0 : bandOK 454 93111840000000 forkPage0 227 45 0 45 = true :=
  by decide +kernel
theorem h5_1 : bandOK 454 93111840000000 forkPage0 227 45 45 45 = true :=
  by decide +kernel
theorem h5_2 : bandOK 454 93111840000000 forkPage0 227 45 90 46 = true :=
  by decide +kernel
theorem h5_3 : bandOK 454 93111840000000 forkPage0 227 45 136 45 = true :=
  by decide +kernel
theorem h5_4 : bandOK 454 93111840000000 forkPage0 227 45 181 46 = true :=
  by decide +kernel

theorem t6 : cornerOK 454 93111840000000 forkPage0 272 45 = true := by decide +kernel
theorem h6_0 : bandOK 454 93111840000000 forkPage0 272 45 0 45 = true :=
  by decide +kernel
theorem h6_1 : bandOK 454 93111840000000 forkPage0 272 45 45 45 = true :=
  by decide +kernel
theorem h6_2 : bandOK 454 93111840000000 forkPage0 272 45 90 46 = true :=
  by decide +kernel
theorem h6_3 : bandOK 454 93111840000000 forkPage0 272 45 136 45 = true :=
  by decide +kernel
theorem h6_4 : bandOK 454 93111840000000 forkPage0 272 45 181 46 = true :=
  by decide +kernel
theorem h6_5 : bandOK 454 93111840000000 forkPage0 272 45 227 45 = true :=
  by decide +kernel

theorem t7 : cornerOK 454 93111840000000 forkPage0 317 46 = true := by decide +kernel
theorem h7_0 : bandOK 454 93111840000000 forkPage0 317 46 0 45 = true :=
  by decide +kernel
theorem h7_1 : bandOK 454 93111840000000 forkPage0 317 46 45 45 = true :=
  by decide +kernel
theorem h7_2 : bandOK 454 93111840000000 forkPage0 317 46 90 46 = true :=
  by decide +kernel
theorem h7_3 : bandOK 454 93111840000000 forkPage0 317 46 136 45 = true :=
  by decide +kernel
theorem h7_4 : bandOK 454 93111840000000 forkPage0 317 46 181 46 = true :=
  by decide +kernel
theorem h7_5 : bandOK 454 93111840000000 forkPage0 317 46 227 45 = true :=
  by decide +kernel
theorem h7_6 : bandOK 454 93111840000000 forkPage0 317 46 272 45 = true :=
  by decide +kernel

theorem t8 : cornerOK 454 93111840000000 forkPage0 363 45 = true := by decide +kernel
theorem h8_0 : bandOK 454 93111840000000 forkPage0 363 45 0 45 = true :=
  by decide +kernel
theorem h8_1 : bandOK 454 93111840000000 forkPage0 363 45 45 45 = true :=
  by decide +kernel
theorem h8_2 : bandOK 454 93111840000000 forkPage0 363 45 90 46 = true :=
  by decide +kernel
theorem h8_3 : bandOK 454 93111840000000 forkPage0 363 45 136 45 = true :=
  by decide +kernel
theorem h8_4 : bandOK 454 93111840000000 forkPage0 363 45 181 46 = true :=
  by decide +kernel
theorem h8_5 : bandOK 454 93111840000000 forkPage0 363 45 227 45 = true :=
  by decide +kernel
theorem h8_6 : bandOK 454 93111840000000 forkPage0 363 45 272 45 = true :=
  by decide +kernel
theorem h8_7 : bandOK 454 93111840000000 forkPage0 363 45 317 46 = true :=
  by decide +kernel

theorem t9 : cornerOK 454 93111840000000 forkPage0 408 46 = true := by decide +kernel
theorem h9_0 : bandOK 454 93111840000000 forkPage0 408 46 0 45 = true :=
  by decide +kernel
theorem h9_1 : bandOK 454 93111840000000 forkPage0 408 46 45 45 = true :=
  by decide +kernel
theorem h9_2 : bandOK 454 93111840000000 forkPage0 408 46 90 46 = true :=
  by decide +kernel
theorem h9_3 : bandOK 454 93111840000000 forkPage0 408 46 136 45 = true :=
  by decide +kernel
theorem h9_4 : bandOK 454 93111840000000 forkPage0 408 46 181 46 = true :=
  by decide +kernel
theorem h9_5 : bandOK 454 93111840000000 forkPage0 408 46 227 45 = true :=
  by decide +kernel
theorem h9_6 : bandOK 454 93111840000000 forkPage0 408 46 272 45 = true :=
  by decide +kernel
theorem h9_7 : bandOK 454 93111840000000 forkPage0 408 46 317 46 = true :=
  by decide +kernel
theorem h9_8 : bandOK 454 93111840000000 forkPage0 408 46 363 45 = true :=
  by decide +kernel

theorem end0 : Corner 454 93111840000000 forkPage0 0 45 :=
  tri t0

theorem end1 : Corner 454 93111840000000 forkPage0 0 90 :=
  join end0 (tri t1)
    (rect h1_0)

theorem end2 : Corner 454 93111840000000 forkPage0 0 136 :=
  join end1 (tri t2)
    (beside (rect h2_0) (rect h2_1))

theorem end3 : Corner 454 93111840000000 forkPage0 0 181 :=
  join end2 (tri t3)
    (beside (rect h3_0) (beside (rect h3_1) (rect h3_2)))

theorem end4 : Corner 454 93111840000000 forkPage0 0 227 :=
  join end3 (tri t4)
    (beside (beside (rect h4_0) (rect h4_1)) (beside (rect h4_2) (rect h4_3)))

theorem end5 : Corner 454 93111840000000 forkPage0 0 272 :=
  join end4 (tri t5)
    (beside (beside (rect h5_0) (rect h5_1)) (beside (rect h5_2) (beside (rect h5_3) (rect h5_4))))

theorem end6 : Corner 454 93111840000000 forkPage0 0 317 :=
  join end5 (tri t6)
    (beside (beside (rect h6_0) (beside (rect h6_1) (rect h6_2))) (beside (rect h6_3) (beside (rect h6_4) (rect h6_5))))

theorem end7 : Corner 454 93111840000000 forkPage0 0 363 :=
  join end6 (tri t7)
    (beside (beside (rect h7_0) (beside (rect h7_1) (rect h7_2))) (beside (beside (rect h7_3) (rect h7_4)) (beside (rect h7_5) (rect h7_6))))

theorem end8 : Corner 454 93111840000000 forkPage0 0 408 :=
  join end7 (tri t8)
    (beside (beside (beside (rect h8_0) (rect h8_1)) (beside (rect h8_2) (rect h8_3))) (beside (beside (rect h8_4) (rect h8_5)) (beside (rect h8_6) (rect h8_7))))

theorem end9 : Corner 454 93111840000000 forkPage0 0 454 :=
  join end8 (tri t9)
    (beside (beside (beside (rect h9_0) (rect h9_1)) (beside (rect h9_2) (rect h9_3))) (beside (beside (rect h9_4) (rect h9_5)) (beside (rect h9_6) (beside (rect h9_7) (rect h9_8)))))

theorem positive : ValidRows 454 93111840000000 forkPage0 :=
  ⟨by decide,mass_ok,end9⟩

end Nematic.Gram.Catalog.ForkPage0
