module

public import Nematic.DataTailPage3
public import Nematic.GramRegions

/-! Integer Gram checks for tail in sector 3. -/

@[expose] public section
namespace Nematic.Gram.Catalog.TailPage3

set_option maxHeartbeats 0
set_option maxRecDepth 8000

theorem mass_ok : weights 858 tailPage3 = true := by decide +kernel

theorem t0 : cornerOK 858 127629600000000 tailPage3 0 47 = true := by decide +kernel

theorem t1 : cornerOK 858 127629600000000 tailPage3 47 48 = true := by decide +kernel
theorem h1_0 : bandOK 858 127629600000000 tailPage3 47 48 0 47 = true :=
  by decide +kernel

theorem t2 : cornerOK 858 127629600000000 tailPage3 95 48 = true := by decide +kernel
theorem h2_0 : bandOK 858 127629600000000 tailPage3 95 48 0 47 = true :=
  by decide +kernel
theorem h2_1 : bandOK 858 127629600000000 tailPage3 95 48 47 48 = true :=
  by decide +kernel

theorem t3 : cornerOK 858 127629600000000 tailPage3 143 47 = true := by decide +kernel
theorem h3_0 : bandOK 858 127629600000000 tailPage3 143 47 0 47 = true :=
  by decide +kernel
theorem h3_1 : bandOK 858 127629600000000 tailPage3 143 47 47 48 = true :=
  by decide +kernel
theorem h3_2 : bandOK 858 127629600000000 tailPage3 143 47 95 48 = true :=
  by decide +kernel

theorem t4 : cornerOK 858 127629600000000 tailPage3 190 48 = true := by decide +kernel
theorem h4_0 : bandOK 858 127629600000000 tailPage3 190 48 0 47 = true :=
  by decide +kernel
theorem h4_1 : bandOK 858 127629600000000 tailPage3 190 48 47 48 = true :=
  by decide +kernel
theorem h4_2 : bandOK 858 127629600000000 tailPage3 190 48 95 48 = true :=
  by decide +kernel
theorem h4_3 : bandOK 858 127629600000000 tailPage3 190 48 143 47 = true :=
  by decide +kernel

theorem t5 : cornerOK 858 127629600000000 tailPage3 238 48 = true := by decide +kernel
theorem h5_0 : bandOK 858 127629600000000 tailPage3 238 48 0 47 = true :=
  by decide +kernel
theorem h5_1 : bandOK 858 127629600000000 tailPage3 238 48 47 48 = true :=
  by decide +kernel
theorem h5_2 : bandOK 858 127629600000000 tailPage3 238 48 95 48 = true :=
  by decide +kernel
theorem h5_3 : bandOK 858 127629600000000 tailPage3 238 48 143 47 = true :=
  by decide +kernel
theorem h5_4 : bandOK 858 127629600000000 tailPage3 238 48 190 48 = true :=
  by decide +kernel

theorem t6 : cornerOK 858 127629600000000 tailPage3 286 47 = true := by decide +kernel
theorem h6_0 : bandOK 858 127629600000000 tailPage3 286 47 0 47 = true :=
  by decide +kernel
theorem h6_1 : bandOK 858 127629600000000 tailPage3 286 47 47 48 = true :=
  by decide +kernel
theorem h6_2 : bandOK 858 127629600000000 tailPage3 286 47 95 48 = true :=
  by decide +kernel
theorem h6_3 : bandOK 858 127629600000000 tailPage3 286 47 143 47 = true :=
  by decide +kernel
theorem h6_4 : bandOK 858 127629600000000 tailPage3 286 47 190 48 = true :=
  by decide +kernel
theorem h6_5 : bandOK 858 127629600000000 tailPage3 286 47 238 48 = true :=
  by decide +kernel

theorem t7 : cornerOK 858 127629600000000 tailPage3 333 48 = true := by decide +kernel
theorem h7_0 : bandOK 858 127629600000000 tailPage3 333 48 0 47 = true :=
  by decide +kernel
theorem h7_1 : bandOK 858 127629600000000 tailPage3 333 48 47 48 = true :=
  by decide +kernel
theorem h7_2 : bandOK 858 127629600000000 tailPage3 333 48 95 48 = true :=
  by decide +kernel
theorem h7_3 : bandOK 858 127629600000000 tailPage3 333 48 143 47 = true :=
  by decide +kernel
theorem h7_4 : bandOK 858 127629600000000 tailPage3 333 48 190 48 = true :=
  by decide +kernel
theorem h7_5 : bandOK 858 127629600000000 tailPage3 333 48 238 48 = true :=
  by decide +kernel
theorem h7_6 : bandOK 858 127629600000000 tailPage3 333 48 286 47 = true :=
  by decide +kernel

theorem t8 : cornerOK 858 127629600000000 tailPage3 381 48 = true := by decide +kernel
theorem h8_0 : bandOK 858 127629600000000 tailPage3 381 48 0 47 = true :=
  by decide +kernel
theorem h8_1 : bandOK 858 127629600000000 tailPage3 381 48 47 48 = true :=
  by decide +kernel
theorem h8_2 : bandOK 858 127629600000000 tailPage3 381 48 95 48 = true :=
  by decide +kernel
theorem h8_3 : bandOK 858 127629600000000 tailPage3 381 48 143 47 = true :=
  by decide +kernel
theorem h8_4 : bandOK 858 127629600000000 tailPage3 381 48 190 48 = true :=
  by decide +kernel
theorem h8_5 : bandOK 858 127629600000000 tailPage3 381 48 238 48 = true :=
  by decide +kernel
theorem h8_6 : bandOK 858 127629600000000 tailPage3 381 48 286 47 = true :=
  by decide +kernel
theorem h8_7 : bandOK 858 127629600000000 tailPage3 381 48 333 48 = true :=
  by decide +kernel

theorem t9 : cornerOK 858 127629600000000 tailPage3 429 47 = true := by decide +kernel
theorem h9_0 : bandOK 858 127629600000000 tailPage3 429 47 0 47 = true :=
  by decide +kernel
theorem h9_1 : bandOK 858 127629600000000 tailPage3 429 47 47 48 = true :=
  by decide +kernel
theorem h9_2 : bandOK 858 127629600000000 tailPage3 429 47 95 48 = true :=
  by decide +kernel
theorem h9_3 : bandOK 858 127629600000000 tailPage3 429 47 143 47 = true :=
  by decide +kernel
theorem h9_4 : bandOK 858 127629600000000 tailPage3 429 47 190 48 = true :=
  by decide +kernel
theorem h9_5 : bandOK 858 127629600000000 tailPage3 429 47 238 48 = true :=
  by decide +kernel
theorem h9_6 : bandOK 858 127629600000000 tailPage3 429 47 286 47 = true :=
  by decide +kernel
theorem h9_7 : bandOK 858 127629600000000 tailPage3 429 47 333 48 = true :=
  by decide +kernel
theorem h9_8 : bandOK 858 127629600000000 tailPage3 429 47 381 48 = true :=
  by decide +kernel

theorem t10 : cornerOK 858 127629600000000 tailPage3 476 48 = true := by decide +kernel
theorem h10_0 : bandOK 858 127629600000000 tailPage3 476 48 0 47 = true :=
  by decide +kernel
theorem h10_1 : bandOK 858 127629600000000 tailPage3 476 48 47 48 = true :=
  by decide +kernel
theorem h10_2 : bandOK 858 127629600000000 tailPage3 476 48 95 48 = true :=
  by decide +kernel
theorem h10_3 : bandOK 858 127629600000000 tailPage3 476 48 143 47 = true :=
  by decide +kernel
theorem h10_4 : bandOK 858 127629600000000 tailPage3 476 48 190 48 = true :=
  by decide +kernel
theorem h10_5 : bandOK 858 127629600000000 tailPage3 476 48 238 48 = true :=
  by decide +kernel
theorem h10_6 : bandOK 858 127629600000000 tailPage3 476 48 286 47 = true :=
  by decide +kernel
theorem h10_7 : bandOK 858 127629600000000 tailPage3 476 48 333 48 = true :=
  by decide +kernel
theorem h10_8 : bandOK 858 127629600000000 tailPage3 476 48 381 48 = true :=
  by decide +kernel
theorem h10_9 : bandOK 858 127629600000000 tailPage3 476 48 429 47 = true :=
  by decide +kernel

theorem t11 : cornerOK 858 127629600000000 tailPage3 524 48 = true := by decide +kernel
theorem h11_0 : bandOK 858 127629600000000 tailPage3 524 48 0 47 = true :=
  by decide +kernel
theorem h11_1 : bandOK 858 127629600000000 tailPage3 524 48 47 48 = true :=
  by decide +kernel
theorem h11_2 : bandOK 858 127629600000000 tailPage3 524 48 95 48 = true :=
  by decide +kernel
theorem h11_3 : bandOK 858 127629600000000 tailPage3 524 48 143 47 = true :=
  by decide +kernel
theorem h11_4 : bandOK 858 127629600000000 tailPage3 524 48 190 48 = true :=
  by decide +kernel
theorem h11_5 : bandOK 858 127629600000000 tailPage3 524 48 238 48 = true :=
  by decide +kernel
theorem h11_6 : bandOK 858 127629600000000 tailPage3 524 48 286 47 = true :=
  by decide +kernel
theorem h11_7 : bandOK 858 127629600000000 tailPage3 524 48 333 48 = true :=
  by decide +kernel
theorem h11_8 : bandOK 858 127629600000000 tailPage3 524 48 381 48 = true :=
  by decide +kernel
theorem h11_9 : bandOK 858 127629600000000 tailPage3 524 48 429 47 = true :=
  by decide +kernel
theorem h11_10 : bandOK 858 127629600000000 tailPage3 524 48 476 48 = true :=
  by decide +kernel

theorem t12 : cornerOK 858 127629600000000 tailPage3 572 47 = true := by decide +kernel
theorem h12_0 : bandOK 858 127629600000000 tailPage3 572 47 0 47 = true :=
  by decide +kernel
theorem h12_1 : bandOK 858 127629600000000 tailPage3 572 47 47 48 = true :=
  by decide +kernel
theorem h12_2 : bandOK 858 127629600000000 tailPage3 572 47 95 48 = true :=
  by decide +kernel
theorem h12_3 : bandOK 858 127629600000000 tailPage3 572 47 143 47 = true :=
  by decide +kernel
theorem h12_4 : bandOK 858 127629600000000 tailPage3 572 47 190 48 = true :=
  by decide +kernel
theorem h12_5 : bandOK 858 127629600000000 tailPage3 572 47 238 48 = true :=
  by decide +kernel
theorem h12_6 : bandOK 858 127629600000000 tailPage3 572 47 286 47 = true :=
  by decide +kernel
theorem h12_7 : bandOK 858 127629600000000 tailPage3 572 47 333 48 = true :=
  by decide +kernel
theorem h12_8 : bandOK 858 127629600000000 tailPage3 572 47 381 48 = true :=
  by decide +kernel
theorem h12_9 : bandOK 858 127629600000000 tailPage3 572 47 429 47 = true :=
  by decide +kernel
theorem h12_10 : bandOK 858 127629600000000 tailPage3 572 47 476 48 = true :=
  by decide +kernel
theorem h12_11 : bandOK 858 127629600000000 tailPage3 572 47 524 48 = true :=
  by decide +kernel

theorem t13 : cornerOK 858 127629600000000 tailPage3 619 48 = true := by decide +kernel
theorem h13_0 : bandOK 858 127629600000000 tailPage3 619 48 0 47 = true :=
  by decide +kernel
theorem h13_1 : bandOK 858 127629600000000 tailPage3 619 48 47 48 = true :=
  by decide +kernel
theorem h13_2 : bandOK 858 127629600000000 tailPage3 619 48 95 48 = true :=
  by decide +kernel
theorem h13_3 : bandOK 858 127629600000000 tailPage3 619 48 143 47 = true :=
  by decide +kernel
theorem h13_4 : bandOK 858 127629600000000 tailPage3 619 48 190 48 = true :=
  by decide +kernel
theorem h13_5 : bandOK 858 127629600000000 tailPage3 619 48 238 48 = true :=
  by decide +kernel
theorem h13_6 : bandOK 858 127629600000000 tailPage3 619 48 286 47 = true :=
  by decide +kernel
theorem h13_7 : bandOK 858 127629600000000 tailPage3 619 48 333 48 = true :=
  by decide +kernel
theorem h13_8 : bandOK 858 127629600000000 tailPage3 619 48 381 48 = true :=
  by decide +kernel
theorem h13_9 : bandOK 858 127629600000000 tailPage3 619 48 429 47 = true :=
  by decide +kernel
theorem h13_10 : bandOK 858 127629600000000 tailPage3 619 48 476 48 = true :=
  by decide +kernel
theorem h13_11 : bandOK 858 127629600000000 tailPage3 619 48 524 48 = true :=
  by decide +kernel
theorem h13_12 : bandOK 858 127629600000000 tailPage3 619 48 572 47 = true :=
  by decide +kernel

theorem t14 : cornerOK 858 127629600000000 tailPage3 667 48 = true := by decide +kernel
theorem h14_0 : bandOK 858 127629600000000 tailPage3 667 48 0 47 = true :=
  by decide +kernel
theorem h14_1 : bandOK 858 127629600000000 tailPage3 667 48 47 48 = true :=
  by decide +kernel
theorem h14_2 : bandOK 858 127629600000000 tailPage3 667 48 95 48 = true :=
  by decide +kernel
theorem h14_3 : bandOK 858 127629600000000 tailPage3 667 48 143 47 = true :=
  by decide +kernel
theorem h14_4 : bandOK 858 127629600000000 tailPage3 667 48 190 48 = true :=
  by decide +kernel
theorem h14_5 : bandOK 858 127629600000000 tailPage3 667 48 238 48 = true :=
  by decide +kernel
theorem h14_6 : bandOK 858 127629600000000 tailPage3 667 48 286 47 = true :=
  by decide +kernel
theorem h14_7 : bandOK 858 127629600000000 tailPage3 667 48 333 48 = true :=
  by decide +kernel
theorem h14_8 : bandOK 858 127629600000000 tailPage3 667 48 381 48 = true :=
  by decide +kernel
theorem h14_9 : bandOK 858 127629600000000 tailPage3 667 48 429 47 = true :=
  by decide +kernel
theorem h14_10 : bandOK 858 127629600000000 tailPage3 667 48 476 48 = true :=
  by decide +kernel
theorem h14_11 : bandOK 858 127629600000000 tailPage3 667 48 524 48 = true :=
  by decide +kernel
theorem h14_12 : bandOK 858 127629600000000 tailPage3 667 48 572 47 = true :=
  by decide +kernel
theorem h14_13 : bandOK 858 127629600000000 tailPage3 667 48 619 48 = true :=
  by decide +kernel

theorem t15 : cornerOK 858 127629600000000 tailPage3 715 47 = true := by decide +kernel
theorem h15_0 : bandOK 858 127629600000000 tailPage3 715 47 0 47 = true :=
  by decide +kernel
theorem h15_1 : bandOK 858 127629600000000 tailPage3 715 47 47 48 = true :=
  by decide +kernel
theorem h15_2 : bandOK 858 127629600000000 tailPage3 715 47 95 48 = true :=
  by decide +kernel
theorem h15_3 : bandOK 858 127629600000000 tailPage3 715 47 143 47 = true :=
  by decide +kernel
theorem h15_4 : bandOK 858 127629600000000 tailPage3 715 47 190 48 = true :=
  by decide +kernel
theorem h15_5 : bandOK 858 127629600000000 tailPage3 715 47 238 48 = true :=
  by decide +kernel
theorem h15_6 : bandOK 858 127629600000000 tailPage3 715 47 286 47 = true :=
  by decide +kernel
theorem h15_7 : bandOK 858 127629600000000 tailPage3 715 47 333 48 = true :=
  by decide +kernel
theorem h15_8 : bandOK 858 127629600000000 tailPage3 715 47 381 48 = true :=
  by decide +kernel
theorem h15_9 : bandOK 858 127629600000000 tailPage3 715 47 429 47 = true :=
  by decide +kernel
theorem h15_10 : bandOK 858 127629600000000 tailPage3 715 47 476 48 = true :=
  by decide +kernel
theorem h15_11 : bandOK 858 127629600000000 tailPage3 715 47 524 48 = true :=
  by decide +kernel
theorem h15_12 : bandOK 858 127629600000000 tailPage3 715 47 572 47 = true :=
  by decide +kernel
theorem h15_13 : bandOK 858 127629600000000 tailPage3 715 47 619 48 = true :=
  by decide +kernel
theorem h15_14 : bandOK 858 127629600000000 tailPage3 715 47 667 48 = true :=
  by decide +kernel

theorem t16 : cornerOK 858 127629600000000 tailPage3 762 48 = true := by decide +kernel
theorem h16_0 : bandOK 858 127629600000000 tailPage3 762 48 0 47 = true :=
  by decide +kernel
theorem h16_1 : bandOK 858 127629600000000 tailPage3 762 48 47 48 = true :=
  by decide +kernel
theorem h16_2 : bandOK 858 127629600000000 tailPage3 762 48 95 48 = true :=
  by decide +kernel
theorem h16_3 : bandOK 858 127629600000000 tailPage3 762 48 143 47 = true :=
  by decide +kernel
theorem h16_4 : bandOK 858 127629600000000 tailPage3 762 48 190 48 = true :=
  by decide +kernel
theorem h16_5 : bandOK 858 127629600000000 tailPage3 762 48 238 48 = true :=
  by decide +kernel
theorem h16_6 : bandOK 858 127629600000000 tailPage3 762 48 286 47 = true :=
  by decide +kernel
theorem h16_7 : bandOK 858 127629600000000 tailPage3 762 48 333 48 = true :=
  by decide +kernel
theorem h16_8 : bandOK 858 127629600000000 tailPage3 762 48 381 48 = true :=
  by decide +kernel
theorem h16_9 : bandOK 858 127629600000000 tailPage3 762 48 429 47 = true :=
  by decide +kernel
theorem h16_10 : bandOK 858 127629600000000 tailPage3 762 48 476 48 = true :=
  by decide +kernel
theorem h16_11 : bandOK 858 127629600000000 tailPage3 762 48 524 48 = true :=
  by decide +kernel
theorem h16_12 : bandOK 858 127629600000000 tailPage3 762 48 572 47 = true :=
  by decide +kernel
theorem h16_13 : bandOK 858 127629600000000 tailPage3 762 48 619 48 = true :=
  by decide +kernel
theorem h16_14 : bandOK 858 127629600000000 tailPage3 762 48 667 48 = true :=
  by decide +kernel
theorem h16_15 : bandOK 858 127629600000000 tailPage3 762 48 715 47 = true :=
  by decide +kernel

theorem t17 : cornerOK 858 127629600000000 tailPage3 810 48 = true := by decide +kernel
theorem h17_0 : bandOK 858 127629600000000 tailPage3 810 48 0 47 = true :=
  by decide +kernel
theorem h17_1 : bandOK 858 127629600000000 tailPage3 810 48 47 48 = true :=
  by decide +kernel
theorem h17_2 : bandOK 858 127629600000000 tailPage3 810 48 95 48 = true :=
  by decide +kernel
theorem h17_3 : bandOK 858 127629600000000 tailPage3 810 48 143 47 = true :=
  by decide +kernel
theorem h17_4 : bandOK 858 127629600000000 tailPage3 810 48 190 48 = true :=
  by decide +kernel
theorem h17_5 : bandOK 858 127629600000000 tailPage3 810 48 238 48 = true :=
  by decide +kernel
theorem h17_6 : bandOK 858 127629600000000 tailPage3 810 48 286 47 = true :=
  by decide +kernel
theorem h17_7 : bandOK 858 127629600000000 tailPage3 810 48 333 48 = true :=
  by decide +kernel
theorem h17_8 : bandOK 858 127629600000000 tailPage3 810 48 381 48 = true :=
  by decide +kernel
theorem h17_9 : bandOK 858 127629600000000 tailPage3 810 48 429 47 = true :=
  by decide +kernel
theorem h17_10 : bandOK 858 127629600000000 tailPage3 810 48 476 48 = true :=
  by decide +kernel
theorem h17_11 : bandOK 858 127629600000000 tailPage3 810 48 524 48 = true :=
  by decide +kernel
theorem h17_12 : bandOK 858 127629600000000 tailPage3 810 48 572 47 = true :=
  by decide +kernel
theorem h17_13 : bandOK 858 127629600000000 tailPage3 810 48 619 48 = true :=
  by decide +kernel
theorem h17_14 : bandOK 858 127629600000000 tailPage3 810 48 667 48 = true :=
  by decide +kernel
theorem h17_15 : bandOK 858 127629600000000 tailPage3 810 48 715 47 = true :=
  by decide +kernel
theorem h17_16 : bandOK 858 127629600000000 tailPage3 810 48 762 48 = true :=
  by decide +kernel

theorem end0 : Corner 858 127629600000000 tailPage3 0 47 :=
  tri t0

theorem end1 : Corner 858 127629600000000 tailPage3 0 95 :=
  join end0 (tri t1)
    (rect h1_0)

theorem end2 : Corner 858 127629600000000 tailPage3 0 143 :=
  join end1 (tri t2)
    (beside (rect h2_0) (rect h2_1))

theorem end3 : Corner 858 127629600000000 tailPage3 0 190 :=
  join end2 (tri t3)
    (beside (rect h3_0) (beside (rect h3_1) (rect h3_2)))

theorem end4 : Corner 858 127629600000000 tailPage3 0 238 :=
  join end3 (tri t4)
    (beside (beside (rect h4_0) (rect h4_1)) (beside (rect h4_2) (rect h4_3)))

theorem end5 : Corner 858 127629600000000 tailPage3 0 286 :=
  join end4 (tri t5)
    (beside (beside (rect h5_0) (rect h5_1)) (beside (rect h5_2) (beside (rect h5_3) (rect h5_4))))

theorem end6 : Corner 858 127629600000000 tailPage3 0 333 :=
  join end5 (tri t6)
    (beside (beside (rect h6_0) (beside (rect h6_1) (rect h6_2))) (beside (rect h6_3) (beside (rect h6_4) (rect h6_5))))

theorem end7 : Corner 858 127629600000000 tailPage3 0 381 :=
  join end6 (tri t7)
    (beside (beside (rect h7_0) (beside (rect h7_1) (rect h7_2))) (beside (beside (rect h7_3) (rect h7_4)) (beside (rect h7_5) (rect h7_6))))

theorem end8 : Corner 858 127629600000000 tailPage3 0 429 :=
  join end7 (tri t8)
    (beside (beside (beside (rect h8_0) (rect h8_1)) (beside (rect h8_2) (rect h8_3))) (beside (beside (rect h8_4) (rect h8_5)) (beside (rect h8_6) (rect h8_7))))

theorem end9 : Corner 858 127629600000000 tailPage3 0 476 :=
  join end8 (tri t9)
    (beside (beside (beside (rect h9_0) (rect h9_1)) (beside (rect h9_2) (rect h9_3))) (beside (beside (rect h9_4) (rect h9_5)) (beside (rect h9_6) (beside (rect h9_7) (rect h9_8)))))

theorem end10 : Corner 858 127629600000000 tailPage3 0 524 :=
  join end9 (tri t10)
    (beside (beside (beside (rect h10_0) (rect h10_1)) (beside (rect h10_2) (beside (rect h10_3) (rect h10_4)))) (beside (beside (rect h10_5) (rect h10_6)) (beside (rect h10_7) (beside (rect h10_8) (rect h10_9)))))

theorem end11 : Corner 858 127629600000000 tailPage3 0 572 :=
  join end10 (tri t11)
    (beside (beside (beside (rect h11_0) (rect h11_1)) (beside (rect h11_2) (beside (rect h11_3) (rect h11_4)))) (beside (beside (rect h11_5) (beside (rect h11_6) (rect h11_7))) (beside (rect h11_8) (beside (rect h11_9) (rect h11_10)))))

theorem end12 : Corner 858 127629600000000 tailPage3 0 619 :=
  join end11 (tri t12)
    (beside (beside (beside (rect h12_0) (beside (rect h12_1) (rect h12_2))) (beside (rect h12_3) (beside (rect h12_4) (rect h12_5)))) (beside (beside (rect h12_6) (beside (rect h12_7) (rect h12_8))) (beside (rect h12_9) (beside (rect h12_10) (rect h12_11)))))

theorem end13 : Corner 858 127629600000000 tailPage3 0 667 :=
  join end12 (tri t13)
    (beside (beside (beside (rect h13_0) (beside (rect h13_1) (rect h13_2))) (beside (rect h13_3) (beside (rect h13_4) (rect h13_5)))) (beside (beside (rect h13_6) (beside (rect h13_7) (rect h13_8))) (beside (beside (rect h13_9) (rect h13_10)) (beside (rect h13_11) (rect h13_12)))))

theorem end14 : Corner 858 127629600000000 tailPage3 0 715 :=
  join end13 (tri t14)
    (beside (beside (beside (rect h14_0) (beside (rect h14_1) (rect h14_2))) (beside (beside (rect h14_3) (rect h14_4)) (beside (rect h14_5) (rect h14_6)))) (beside (beside (rect h14_7) (beside (rect h14_8) (rect h14_9))) (beside (beside (rect h14_10) (rect h14_11)) (beside (rect h14_12) (rect h14_13)))))

theorem end15 : Corner 858 127629600000000 tailPage3 0 762 :=
  join end14 (tri t15)
    (beside (beside (beside (rect h15_0) (beside (rect h15_1) (rect h15_2))) (beside (beside (rect h15_3) (rect h15_4)) (beside (rect h15_5) (rect h15_6)))) (beside (beside (beside (rect h15_7) (rect h15_8)) (beside (rect h15_9) (rect h15_10))) (beside (beside (rect h15_11) (rect h15_12)) (beside (rect h15_13) (rect h15_14)))))

theorem end16 : Corner 858 127629600000000 tailPage3 0 810 :=
  join end15 (tri t16)
    (beside (beside (beside (beside (rect h16_0) (rect h16_1)) (beside (rect h16_2) (rect h16_3))) (beside (beside (rect h16_4) (rect h16_5)) (beside (rect h16_6) (rect h16_7)))) (beside (beside (beside (rect h16_8) (rect h16_9)) (beside (rect h16_10) (rect h16_11))) (beside (beside (rect h16_12) (rect h16_13)) (beside (rect h16_14) (rect h16_15)))))

theorem end17 : Corner 858 127629600000000 tailPage3 0 858 :=
  join end16 (tri t17)
    (beside (beside (beside (beside (rect h17_0) (rect h17_1)) (beside (rect h17_2) (rect h17_3))) (beside (beside (rect h17_4) (rect h17_5)) (beside (rect h17_6) (rect h17_7)))) (beside (beside (beside (rect h17_8) (rect h17_9)) (beside (rect h17_10) (rect h17_11))) (beside (beside (rect h17_12) (rect h17_13)) (beside (rect h17_14) (beside (rect h17_15) (rect h17_16))))))

theorem positive : ValidRows 858 127629600000000 tailPage3 :=
  ⟨by decide,mass_ok,end17⟩

end Nematic.Gram.Catalog.TailPage3
