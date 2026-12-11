import Tau4Covering.KernelReplay
open Tau4Covering.Newton Tau4Covering.WindowPoly
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 262144

private theorem test_0_0 : checkPolynomial ((checks 100 0 (some 77))[0]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_1 : checkPolynomial ((checks 100 0 (some 77))[1]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_2 : checkPolynomial ((checks 100 0 (some 77))[2]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_3 : checkPolynomial ((checks 100 0 (some 77))[3]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_4 : checkPolynomial ((checks 100 0 (some 77))[4]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_5 : checkPolynomial ((checks 100 0 (some 77))[5]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_6 : checkPolynomial ((checks 100 0 (some 77))[6]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_7 : checkPolynomial ((checks 100 0 (some 77))[7]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_8 : checkPolynomial ((checks 100 0 (some 77))[8]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_9 : checkPolynomial ((checks 100 0 (some 77))[9]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_10 : checkPolynomial ((checks 100 0 (some 77))[10]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_11 : checkPolynomial ((checks 100 0 (some 77))[11]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_12 : checkPolynomial ((checks 100 0 (some 77))[12]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_13 : checkPolynomial ((checks 100 0 (some 77))[13]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_14 : checkPolynomial ((checks 100 0 (some 77))[14]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_15 : checkPolynomial ((checks 100 0 (some 77))[15]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_16 : checkPolynomial ((checks 100 0 (some 77))[16]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_17 : checkPolynomial ((checks 100 0 (some 77))[17]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_18 : checkPolynomial ((checks 100 0 (some 77))[18]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_19 : checkPolynomial ((checks 100 0 (some 77))[19]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_20 : checkPolynomial ((checks 100 0 (some 77))[20]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_21 : checkPolynomial ((checks 100 0 (some 77))[21]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_22 : checkPolynomial ((checks 100 0 (some 77))[22]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_23 : checkPolynomial ((checks 100 0 (some 77))[23]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_24 : checkPolynomial ((checks 100 0 (some 77))[24]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_25 : checkPolynomial ((checks 100 0 (some 77))[25]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_26 : checkPolynomial ((checks 100 0 (some 77))[26]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_27 : checkPolynomial ((checks 100 0 (some 77))[27]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_28 : checkPolynomial ((checks 100 0 (some 77))[28]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_29 : checkPolynomial ((checks 100 0 (some 77))[29]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_30 : checkPolynomial ((checks 100 0 (some 77))[30]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_31 : checkPolynomial ((checks 100 0 (some 77))[31]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_32 : checkPolynomial ((checks 100 0 (some 77))[32]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_33 : checkPolynomial ((checks 100 0 (some 77))[33]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_34 : checkPolynomial ((checks 100 0 (some 77))[34]!) 99 70 (some 5888)=true := by decide +kernel
private theorem test_0_35 : checkPolynomial ((checks 100 0 (some 77))[35]!) 99 70 (some 5888)=true := by decide +kernel
private theorem cell_0 : checkCell 100 (⟨370,(some 5888),(some 77),0⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_0_0,test_0_1,test_0_2,test_0_3,test_0_4,test_0_5,test_0_6,test_0_7,test_0_8,test_0_9,test_0_10,test_0_11,test_0_12,test_0_13,test_0_14,test_0_15,test_0_16,test_0_17,test_0_18,test_0_19,test_0_20,test_0_21,test_0_22,test_0_23,test_0_24,test_0_25,test_0_26,test_0_27,test_0_28,test_0_29,test_0_30,test_0_31,test_0_32,test_0_33,test_0_34,test_0_35,trivial⟩
private theorem test_1_0 : checkPolynomial ((checks 100 0 (some 94))[0]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_1 : checkPolynomial ((checks 100 0 (some 94))[1]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_2 : checkPolynomial ((checks 100 0 (some 94))[2]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_3 : checkPolynomial ((checks 100 0 (some 94))[3]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_4 : checkPolynomial ((checks 100 0 (some 94))[4]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_5 : checkPolynomial ((checks 100 0 (some 94))[5]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_6 : checkPolynomial ((checks 100 0 (some 94))[6]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_7 : checkPolynomial ((checks 100 0 (some 94))[7]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_8 : checkPolynomial ((checks 100 0 (some 94))[8]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_9 : checkPolynomial ((checks 100 0 (some 94))[9]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_10 : checkPolynomial ((checks 100 0 (some 94))[10]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_11 : checkPolynomial ((checks 100 0 (some 94))[11]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_12 : checkPolynomial ((checks 100 0 (some 94))[12]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_13 : checkPolynomial ((checks 100 0 (some 94))[13]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_14 : checkPolynomial ((checks 100 0 (some 94))[14]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_15 : checkPolynomial ((checks 100 0 (some 94))[15]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_16 : checkPolynomial ((checks 100 0 (some 94))[16]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_17 : checkPolynomial ((checks 100 0 (some 94))[17]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_18 : checkPolynomial ((checks 100 0 (some 94))[18]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_19 : checkPolynomial ((checks 100 0 (some 94))[19]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_20 : checkPolynomial ((checks 100 0 (some 94))[20]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_21 : checkPolynomial ((checks 100 0 (some 94))[21]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_22 : checkPolynomial ((checks 100 0 (some 94))[22]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_23 : checkPolynomial ((checks 100 0 (some 94))[23]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_24 : checkPolynomial ((checks 100 0 (some 94))[24]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_25 : checkPolynomial ((checks 100 0 (some 94))[25]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_26 : checkPolynomial ((checks 100 0 (some 94))[26]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_27 : checkPolynomial ((checks 100 0 (some 94))[27]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_28 : checkPolynomial ((checks 100 0 (some 94))[28]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_29 : checkPolynomial ((checks 100 0 (some 94))[29]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_30 : checkPolynomial ((checks 100 0 (some 94))[30]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_31 : checkPolynomial ((checks 100 0 (some 94))[31]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_32 : checkPolynomial ((checks 100 0 (some 94))[32]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_33 : checkPolynomial ((checks 100 0 (some 94))[33]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_34 : checkPolynomial ((checks 100 0 (some 94))[34]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem test_1_35 : checkPolynomial ((checks 100 0 (some 94))[35]!) 99 5959 (some 3128)=true := by decide +kernel
private theorem cell_1 : checkCell 100 (⟨6259,(some 3128),(some 94),0⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_1_0,test_1_1,test_1_2,test_1_3,test_1_4,test_1_5,test_1_6,test_1_7,test_1_8,test_1_9,test_1_10,test_1_11,test_1_12,test_1_13,test_1_14,test_1_15,test_1_16,test_1_17,test_1_18,test_1_19,test_1_20,test_1_21,test_1_22,test_1_23,test_1_24,test_1_25,test_1_26,test_1_27,test_1_28,test_1_29,test_1_30,test_1_31,test_1_32,test_1_33,test_1_34,test_1_35,trivial⟩
private theorem test_2_0 : checkPolynomial ((checks 100 0 (some 95))[0]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_1 : checkPolynomial ((checks 100 0 (some 95))[1]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_2 : checkPolynomial ((checks 100 0 (some 95))[2]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_3 : checkPolynomial ((checks 100 0 (some 95))[3]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_4 : checkPolynomial ((checks 100 0 (some 95))[4]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_5 : checkPolynomial ((checks 100 0 (some 95))[5]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_6 : checkPolynomial ((checks 100 0 (some 95))[6]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_7 : checkPolynomial ((checks 100 0 (some 95))[7]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_8 : checkPolynomial ((checks 100 0 (some 95))[8]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_9 : checkPolynomial ((checks 100 0 (some 95))[9]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_10 : checkPolynomial ((checks 100 0 (some 95))[10]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_11 : checkPolynomial ((checks 100 0 (some 95))[11]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_12 : checkPolynomial ((checks 100 0 (some 95))[12]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_13 : checkPolynomial ((checks 100 0 (some 95))[13]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_14 : checkPolynomial ((checks 100 0 (some 95))[14]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_15 : checkPolynomial ((checks 100 0 (some 95))[15]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_16 : checkPolynomial ((checks 100 0 (some 95))[16]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_17 : checkPolynomial ((checks 100 0 (some 95))[17]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_18 : checkPolynomial ((checks 100 0 (some 95))[18]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_19 : checkPolynomial ((checks 100 0 (some 95))[19]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_20 : checkPolynomial ((checks 100 0 (some 95))[20]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_21 : checkPolynomial ((checks 100 0 (some 95))[21]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_22 : checkPolynomial ((checks 100 0 (some 95))[22]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_23 : checkPolynomial ((checks 100 0 (some 95))[23]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_24 : checkPolynomial ((checks 100 0 (some 95))[24]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_25 : checkPolynomial ((checks 100 0 (some 95))[25]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_26 : checkPolynomial ((checks 100 0 (some 95))[26]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_27 : checkPolynomial ((checks 100 0 (some 95))[27]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_28 : checkPolynomial ((checks 100 0 (some 95))[28]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_29 : checkPolynomial ((checks 100 0 (some 95))[29]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_30 : checkPolynomial ((checks 100 0 (some 95))[30]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_31 : checkPolynomial ((checks 100 0 (some 95))[31]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_32 : checkPolynomial ((checks 100 0 (some 95))[32]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_33 : checkPolynomial ((checks 100 0 (some 95))[33]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_34 : checkPolynomial ((checks 100 0 (some 95))[34]!) 99 9088 (some 293)=true := by decide +kernel
private theorem test_2_35 : checkPolynomial ((checks 100 0 (some 95))[35]!) 99 9088 (some 293)=true := by decide +kernel
private theorem cell_2 : checkCell 100 (⟨9388,(some 293),(some 95),0⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_2_0,test_2_1,test_2_2,test_2_3,test_2_4,test_2_5,test_2_6,test_2_7,test_2_8,test_2_9,test_2_10,test_2_11,test_2_12,test_2_13,test_2_14,test_2_15,test_2_16,test_2_17,test_2_18,test_2_19,test_2_20,test_2_21,test_2_22,test_2_23,test_2_24,test_2_25,test_2_26,test_2_27,test_2_28,test_2_29,test_2_30,test_2_31,test_2_32,test_2_33,test_2_34,test_2_35,trivial⟩
private theorem test_3_0 : checkPolynomial ((checks 100 4 (some 95))[0]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_1 : checkPolynomial ((checks 100 4 (some 95))[1]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_2 : checkPolynomial ((checks 100 4 (some 95))[2]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_3 : checkPolynomial ((checks 100 4 (some 95))[3]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_4 : checkPolynomial ((checks 100 4 (some 95))[4]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_5 : checkPolynomial ((checks 100 4 (some 95))[5]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_6 : checkPolynomial ((checks 100 4 (some 95))[6]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_7 : checkPolynomial ((checks 100 4 (some 95))[7]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_8 : checkPolynomial ((checks 100 4 (some 95))[8]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_9 : checkPolynomial ((checks 100 4 (some 95))[9]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_10 : checkPolynomial ((checks 100 4 (some 95))[10]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_11 : checkPolynomial ((checks 100 4 (some 95))[11]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_12 : checkPolynomial ((checks 100 4 (some 95))[12]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_13 : checkPolynomial ((checks 100 4 (some 95))[13]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_14 : checkPolynomial ((checks 100 4 (some 95))[14]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_15 : checkPolynomial ((checks 100 4 (some 95))[15]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_16 : checkPolynomial ((checks 100 4 (some 95))[16]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_17 : checkPolynomial ((checks 100 4 (some 95))[17]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_18 : checkPolynomial ((checks 100 4 (some 95))[18]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_19 : checkPolynomial ((checks 100 4 (some 95))[19]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_20 : checkPolynomial ((checks 100 4 (some 95))[20]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_21 : checkPolynomial ((checks 100 4 (some 95))[21]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_22 : checkPolynomial ((checks 100 4 (some 95))[22]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_23 : checkPolynomial ((checks 100 4 (some 95))[23]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_24 : checkPolynomial ((checks 100 4 (some 95))[24]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_25 : checkPolynomial ((checks 100 4 (some 95))[25]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_26 : checkPolynomial ((checks 100 4 (some 95))[26]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_27 : checkPolynomial ((checks 100 4 (some 95))[27]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_28 : checkPolynomial ((checks 100 4 (some 95))[28]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_29 : checkPolynomial ((checks 100 4 (some 95))[29]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_30 : checkPolynomial ((checks 100 4 (some 95))[30]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_31 : checkPolynomial ((checks 100 4 (some 95))[31]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_32 : checkPolynomial ((checks 100 4 (some 95))[32]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_33 : checkPolynomial ((checks 100 4 (some 95))[33]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_34 : checkPolynomial ((checks 100 4 (some 95))[34]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem test_3_35 : checkPolynomial ((checks 100 4 (some 95))[35]!) 99 9382 (some 19360)=true := by decide +kernel
private theorem cell_3 : checkCell 100 (⟨9682,(some 19360),(some 95),4⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_3_0,test_3_1,test_3_2,test_3_3,test_3_4,test_3_5,test_3_6,test_3_7,test_3_8,test_3_9,test_3_10,test_3_11,test_3_12,test_3_13,test_3_14,test_3_15,test_3_16,test_3_17,test_3_18,test_3_19,test_3_20,test_3_21,test_3_22,test_3_23,test_3_24,test_3_25,test_3_26,test_3_27,test_3_28,test_3_29,test_3_30,test_3_31,test_3_32,test_3_33,test_3_34,test_3_35,trivial⟩
private theorem test_4_0 : checkPolynomial ((checks 100 1073741820 none)[0]!) 99 28743 none=true := by decide +kernel
private theorem test_4_1 : checkPolynomial ((checks 100 1073741820 none)[1]!) 99 28743 none=true := by decide +kernel
private theorem test_4_2 : checkPolynomial ((checks 100 1073741820 none)[2]!) 99 28743 none=true := by decide +kernel
private theorem test_4_3 : checkPolynomial ((checks 100 1073741820 none)[3]!) 99 28743 none=true := by decide +kernel
private theorem test_4_4 : checkPolynomial ((checks 100 1073741820 none)[4]!) 99 28743 none=true := by decide +kernel
private theorem test_4_5 : checkPolynomial ((checks 100 1073741820 none)[5]!) 99 28743 none=true := by decide +kernel
private theorem test_4_6 : checkPolynomial ((checks 100 1073741820 none)[6]!) 99 28743 none=true := by decide +kernel
private theorem test_4_7 : checkPolynomial ((checks 100 1073741820 none)[7]!) 99 28743 none=true := by decide +kernel
private theorem test_4_8 : checkPolynomial ((checks 100 1073741820 none)[8]!) 99 28743 none=true := by decide +kernel
private theorem test_4_9 : checkPolynomial ((checks 100 1073741820 none)[9]!) 99 28743 none=true := by decide +kernel
private theorem test_4_10 : checkPolynomial ((checks 100 1073741820 none)[10]!) 99 28743 none=true := by decide +kernel
private theorem test_4_11 : checkPolynomial ((checks 100 1073741820 none)[11]!) 99 28743 none=true := by decide +kernel
private theorem test_4_12 : checkPolynomial ((checks 100 1073741820 none)[12]!) 99 28743 none=true := by decide +kernel
private theorem test_4_13 : checkPolynomial ((checks 100 1073741820 none)[13]!) 99 28743 none=true := by decide +kernel
private theorem test_4_14 : checkPolynomial ((checks 100 1073741820 none)[14]!) 99 28743 none=true := by decide +kernel
private theorem test_4_15 : checkPolynomial ((checks 100 1073741820 none)[15]!) 99 28743 none=true := by decide +kernel
private theorem test_4_16 : checkPolynomial ((checks 100 1073741820 none)[16]!) 99 28743 none=true := by decide +kernel
private theorem test_4_17 : checkPolynomial ((checks 100 1073741820 none)[17]!) 99 28743 none=true := by decide +kernel
private theorem test_4_18 : checkPolynomial ((checks 100 1073741820 none)[18]!) 99 28743 none=true := by decide +kernel
private theorem test_4_19 : checkPolynomial ((checks 100 1073741820 none)[19]!) 99 28743 none=true := by decide +kernel
private theorem test_4_20 : checkPolynomial ((checks 100 1073741820 none)[20]!) 99 28743 none=true := by decide +kernel
private theorem test_4_21 : checkPolynomial ((checks 100 1073741820 none)[21]!) 99 28743 none=true := by decide +kernel
private theorem test_4_22 : checkPolynomial ((checks 100 1073741820 none)[22]!) 99 28743 none=true := by decide +kernel
private theorem test_4_23 : checkPolynomial ((checks 100 1073741820 none)[23]!) 99 28743 none=true := by decide +kernel
private theorem test_4_24 : checkPolynomial ((checks 100 1073741820 none)[24]!) 99 28743 none=true := by decide +kernel
private theorem test_4_25 : checkPolynomial ((checks 100 1073741820 none)[25]!) 99 28743 none=true := by decide +kernel
private theorem test_4_26 : checkPolynomial ((checks 100 1073741820 none)[26]!) 99 28743 none=true := by decide +kernel
private theorem test_4_27 : checkPolynomial ((checks 100 1073741820 none)[27]!) 99 28743 none=true := by decide +kernel
private theorem test_4_28 : checkPolynomial ((checks 100 1073741820 none)[28]!) 99 28743 none=true := by decide +kernel
private theorem test_4_29 : checkPolynomial ((checks 100 1073741820 none)[29]!) 99 28743 none=true := by decide +kernel
private theorem test_4_30 : checkPolynomial ((checks 100 1073741820 none)[30]!) 99 28743 none=true := by decide +kernel
private theorem test_4_31 : checkPolynomial ((checks 100 1073741820 none)[31]!) 99 28743 none=true := by decide +kernel
private theorem test_4_32 : checkPolynomial ((checks 100 1073741820 none)[32]!) 99 28743 none=true := by decide +kernel
private theorem test_4_33 : checkPolynomial ((checks 100 1073741820 none)[33]!) 99 28743 none=true := by decide +kernel
private theorem test_4_34 : checkPolynomial ((checks 100 1073741820 none)[34]!) 99 28743 none=true := by decide +kernel
private theorem test_4_35 : checkPolynomial ((checks 100 1073741820 none)[35]!) 99 28743 none=true := by decide +kernel
private theorem cell_4 : checkCell 100 (⟨29043,none,none,1073741820⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_4_0,test_4_1,test_4_2,test_4_3,test_4_4,test_4_5,test_4_6,test_4_7,test_4_8,test_4_9,test_4_10,test_4_11,test_4_12,test_4_13,test_4_14,test_4_15,test_4_16,test_4_17,test_4_18,test_4_19,test_4_20,test_4_21,test_4_22,test_4_23,test_4_24,test_4_25,test_4_26,test_4_27,test_4_28,test_4_29,test_4_30,test_4_31,test_4_32,test_4_33,test_4_34,test_4_35,trivial⟩
theorem certified_100 : checkChain 100 370 (cellsFor 100)=true := by
  change checkChain 100 _ [⟨370,(some 5888),(some 77),0⟩,⟨6259,(some 3128),(some 94),0⟩,⟨9388,(some 293),(some 95),0⟩,⟨9682,(some 19360),(some 95),4⟩,⟨29043,none,none,1073741820⟩]=true
  simp only [checkChain,cell_0,cell_1,cell_2,cell_3,cell_4]
  decide
