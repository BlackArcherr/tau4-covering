import Tau4Covering.KernelReplay
open Tau4Covering.Newton Tau4Covering.WindowPoly
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 262144

private theorem test_0_0 : checkPolynomial ((checks 999 0 (some 824))[0]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_1 : checkPolynomial ((checks 999 0 (some 824))[1]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_2 : checkPolynomial ((checks 999 0 (some 824))[2]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_3 : checkPolynomial ((checks 999 0 (some 824))[3]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_4 : checkPolynomial ((checks 999 0 (some 824))[4]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_5 : checkPolynomial ((checks 999 0 (some 824))[5]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_6 : checkPolynomial ((checks 999 0 (some 824))[6]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_7 : checkPolynomial ((checks 999 0 (some 824))[7]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_8 : checkPolynomial ((checks 999 0 (some 824))[8]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_9 : checkPolynomial ((checks 999 0 (some 824))[9]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_10 : checkPolynomial ((checks 999 0 (some 824))[10]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_11 : checkPolynomial ((checks 999 0 (some 824))[11]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_12 : checkPolynomial ((checks 999 0 (some 824))[12]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_13 : checkPolynomial ((checks 999 0 (some 824))[13]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_14 : checkPolynomial ((checks 999 0 (some 824))[14]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_15 : checkPolynomial ((checks 999 0 (some 824))[15]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_16 : checkPolynomial ((checks 999 0 (some 824))[16]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_17 : checkPolynomial ((checks 999 0 (some 824))[17]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_18 : checkPolynomial ((checks 999 0 (some 824))[18]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_19 : checkPolynomial ((checks 999 0 (some 824))[19]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_20 : checkPolynomial ((checks 999 0 (some 824))[20]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_21 : checkPolynomial ((checks 999 0 (some 824))[21]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_22 : checkPolynomial ((checks 999 0 (some 824))[22]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_23 : checkPolynomial ((checks 999 0 (some 824))[23]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_24 : checkPolynomial ((checks 999 0 (some 824))[24]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_25 : checkPolynomial ((checks 999 0 (some 824))[25]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_26 : checkPolynomial ((checks 999 0 (some 824))[26]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_27 : checkPolynomial ((checks 999 0 (some 824))[27]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_28 : checkPolynomial ((checks 999 0 (some 824))[28]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_29 : checkPolynomial ((checks 999 0 (some 824))[29]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_30 : checkPolynomial ((checks 999 0 (some 824))[30]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_31 : checkPolynomial ((checks 999 0 (some 824))[31]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_32 : checkPolynomial ((checks 999 0 (some 824))[32]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_33 : checkPolynomial ((checks 999 0 (some 824))[33]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_34 : checkPolynomial ((checks 999 0 (some 824))[34]!) 998 699 (some 946176)=true := by decide +kernel
private theorem test_0_35 : checkPolynomial ((checks 999 0 (some 824))[35]!) 998 699 (some 946176)=true := by decide +kernel
private theorem cell_0 : checkCell 999 (⟨3696,(some 946176),(some 824),0⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_0_0,test_0_1,test_0_2,test_0_3,test_0_4,test_0_5,test_0_6,test_0_7,test_0_8,test_0_9,test_0_10,test_0_11,test_0_12,test_0_13,test_0_14,test_0_15,test_0_16,test_0_17,test_0_18,test_0_19,test_0_20,test_0_21,test_0_22,test_0_23,test_0_24,test_0_25,test_0_26,test_0_27,test_0_28,test_0_29,test_0_30,test_0_31,test_0_32,test_0_33,test_0_34,test_0_35,trivial⟩
private theorem test_1_0 : checkPolynomial ((checks 999 0 (some 994))[0]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_1 : checkPolynomial ((checks 999 0 (some 994))[1]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_2 : checkPolynomial ((checks 999 0 (some 994))[2]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_3 : checkPolynomial ((checks 999 0 (some 994))[3]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_4 : checkPolynomial ((checks 999 0 (some 994))[4]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_5 : checkPolynomial ((checks 999 0 (some 994))[5]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_6 : checkPolynomial ((checks 999 0 (some 994))[6]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_7 : checkPolynomial ((checks 999 0 (some 994))[7]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_8 : checkPolynomial ((checks 999 0 (some 994))[8]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_9 : checkPolynomial ((checks 999 0 (some 994))[9]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_10 : checkPolynomial ((checks 999 0 (some 994))[10]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_11 : checkPolynomial ((checks 999 0 (some 994))[11]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_12 : checkPolynomial ((checks 999 0 (some 994))[12]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_13 : checkPolynomial ((checks 999 0 (some 994))[13]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_14 : checkPolynomial ((checks 999 0 (some 994))[14]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_15 : checkPolynomial ((checks 999 0 (some 994))[15]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_16 : checkPolynomial ((checks 999 0 (some 994))[16]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_17 : checkPolynomial ((checks 999 0 (some 994))[17]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_18 : checkPolynomial ((checks 999 0 (some 994))[18]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_19 : checkPolynomial ((checks 999 0 (some 994))[19]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_20 : checkPolynomial ((checks 999 0 (some 994))[20]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_21 : checkPolynomial ((checks 999 0 (some 994))[21]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_22 : checkPolynomial ((checks 999 0 (some 994))[22]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_23 : checkPolynomial ((checks 999 0 (some 994))[23]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_24 : checkPolynomial ((checks 999 0 (some 994))[24]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_25 : checkPolynomial ((checks 999 0 (some 994))[25]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_26 : checkPolynomial ((checks 999 0 (some 994))[26]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_27 : checkPolynomial ((checks 999 0 (some 994))[27]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_28 : checkPolynomial ((checks 999 0 (some 994))[28]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_29 : checkPolynomial ((checks 999 0 (some 994))[29]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_30 : checkPolynomial ((checks 999 0 (some 994))[30]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_31 : checkPolynomial ((checks 999 0 (some 994))[31]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_32 : checkPolynomial ((checks 999 0 (some 994))[32]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_33 : checkPolynomial ((checks 999 0 (some 994))[33]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_34 : checkPolynomial ((checks 999 0 (some 994))[34]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem test_1_35 : checkPolynomial ((checks 999 0 (some 994))[35]!) 998 946876 (some 59367)=true := by decide +kernel
private theorem cell_1 : checkCell 999 (⟨949873,(some 59367),(some 994),0⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_1_0,test_1_1,test_1_2,test_1_3,test_1_4,test_1_5,test_1_6,test_1_7,test_1_8,test_1_9,test_1_10,test_1_11,test_1_12,test_1_13,test_1_14,test_1_15,test_1_16,test_1_17,test_1_18,test_1_19,test_1_20,test_1_21,test_1_22,test_1_23,test_1_24,test_1_25,test_1_26,test_1_27,test_1_28,test_1_29,test_1_30,test_1_31,test_1_32,test_1_33,test_1_34,test_1_35,trivial⟩
private theorem test_2_0 : checkPolynomial ((checks 999 4 (some 994))[0]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_1 : checkPolynomial ((checks 999 4 (some 994))[1]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_2 : checkPolynomial ((checks 999 4 (some 994))[2]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_3 : checkPolynomial ((checks 999 4 (some 994))[3]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_4 : checkPolynomial ((checks 999 4 (some 994))[4]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_5 : checkPolynomial ((checks 999 4 (some 994))[5]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_6 : checkPolynomial ((checks 999 4 (some 994))[6]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_7 : checkPolynomial ((checks 999 4 (some 994))[7]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_8 : checkPolynomial ((checks 999 4 (some 994))[8]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_9 : checkPolynomial ((checks 999 4 (some 994))[9]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_10 : checkPolynomial ((checks 999 4 (some 994))[10]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_11 : checkPolynomial ((checks 999 4 (some 994))[11]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_12 : checkPolynomial ((checks 999 4 (some 994))[12]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_13 : checkPolynomial ((checks 999 4 (some 994))[13]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_14 : checkPolynomial ((checks 999 4 (some 994))[14]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_15 : checkPolynomial ((checks 999 4 (some 994))[15]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_16 : checkPolynomial ((checks 999 4 (some 994))[16]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_17 : checkPolynomial ((checks 999 4 (some 994))[17]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_18 : checkPolynomial ((checks 999 4 (some 994))[18]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_19 : checkPolynomial ((checks 999 4 (some 994))[19]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_20 : checkPolynomial ((checks 999 4 (some 994))[20]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_21 : checkPolynomial ((checks 999 4 (some 994))[21]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_22 : checkPolynomial ((checks 999 4 (some 994))[22]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_23 : checkPolynomial ((checks 999 4 (some 994))[23]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_24 : checkPolynomial ((checks 999 4 (some 994))[24]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_25 : checkPolynomial ((checks 999 4 (some 994))[25]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_26 : checkPolynomial ((checks 999 4 (some 994))[26]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_27 : checkPolynomial ((checks 999 4 (some 994))[27]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_28 : checkPolynomial ((checks 999 4 (some 994))[28]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_29 : checkPolynomial ((checks 999 4 (some 994))[29]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_30 : checkPolynomial ((checks 999 4 (some 994))[30]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_31 : checkPolynomial ((checks 999 4 (some 994))[31]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_32 : checkPolynomial ((checks 999 4 (some 994))[32]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_33 : checkPolynomial ((checks 999 4 (some 994))[33]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_34 : checkPolynomial ((checks 999 4 (some 994))[34]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem test_2_35 : checkPolynomial ((checks 999 4 (some 994))[35]!) 998 1006244 (some 8073920)=true := by decide +kernel
private theorem cell_2 : checkCell 999 (⟨1009241,(some 8073920),(some 994),4⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_2_0,test_2_1,test_2_2,test_2_3,test_2_4,test_2_5,test_2_6,test_2_7,test_2_8,test_2_9,test_2_10,test_2_11,test_2_12,test_2_13,test_2_14,test_2_15,test_2_16,test_2_17,test_2_18,test_2_19,test_2_20,test_2_21,test_2_22,test_2_23,test_2_24,test_2_25,test_2_26,test_2_27,test_2_28,test_2_29,test_2_30,test_2_31,test_2_32,test_2_33,test_2_34,test_2_35,trivial⟩
private theorem test_3_0 : checkPolynomial ((checks 999 1073741820 none)[0]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_1 : checkPolynomial ((checks 999 1073741820 none)[1]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_2 : checkPolynomial ((checks 999 1073741820 none)[2]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_3 : checkPolynomial ((checks 999 1073741820 none)[3]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_4 : checkPolynomial ((checks 999 1073741820 none)[4]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_5 : checkPolynomial ((checks 999 1073741820 none)[5]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_6 : checkPolynomial ((checks 999 1073741820 none)[6]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_7 : checkPolynomial ((checks 999 1073741820 none)[7]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_8 : checkPolynomial ((checks 999 1073741820 none)[8]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_9 : checkPolynomial ((checks 999 1073741820 none)[9]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_10 : checkPolynomial ((checks 999 1073741820 none)[10]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_11 : checkPolynomial ((checks 999 1073741820 none)[11]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_12 : checkPolynomial ((checks 999 1073741820 none)[12]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_13 : checkPolynomial ((checks 999 1073741820 none)[13]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_14 : checkPolynomial ((checks 999 1073741820 none)[14]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_15 : checkPolynomial ((checks 999 1073741820 none)[15]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_16 : checkPolynomial ((checks 999 1073741820 none)[16]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_17 : checkPolynomial ((checks 999 1073741820 none)[17]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_18 : checkPolynomial ((checks 999 1073741820 none)[18]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_19 : checkPolynomial ((checks 999 1073741820 none)[19]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_20 : checkPolynomial ((checks 999 1073741820 none)[20]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_21 : checkPolynomial ((checks 999 1073741820 none)[21]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_22 : checkPolynomial ((checks 999 1073741820 none)[22]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_23 : checkPolynomial ((checks 999 1073741820 none)[23]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_24 : checkPolynomial ((checks 999 1073741820 none)[24]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_25 : checkPolynomial ((checks 999 1073741820 none)[25]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_26 : checkPolynomial ((checks 999 1073741820 none)[26]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_27 : checkPolynomial ((checks 999 1073741820 none)[27]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_28 : checkPolynomial ((checks 999 1073741820 none)[28]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_29 : checkPolynomial ((checks 999 1073741820 none)[29]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_30 : checkPolynomial ((checks 999 1073741820 none)[30]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_31 : checkPolynomial ((checks 999 1073741820 none)[31]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_32 : checkPolynomial ((checks 999 1073741820 none)[32]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_33 : checkPolynomial ((checks 999 1073741820 none)[33]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_34 : checkPolynomial ((checks 999 1073741820 none)[34]!) 998 9080165 none=true := by decide +kernel
private theorem test_3_35 : checkPolynomial ((checks 999 1073741820 none)[35]!) 998 9080165 none=true := by decide +kernel
private theorem cell_3 : checkCell 999 (⟨9083162,none,none,1073741820⟩ : Cell)=true := by
  apply cell_of_each _ _ (by decide)
  exact ⟨test_3_0,test_3_1,test_3_2,test_3_3,test_3_4,test_3_5,test_3_6,test_3_7,test_3_8,test_3_9,test_3_10,test_3_11,test_3_12,test_3_13,test_3_14,test_3_15,test_3_16,test_3_17,test_3_18,test_3_19,test_3_20,test_3_21,test_3_22,test_3_23,test_3_24,test_3_25,test_3_26,test_3_27,test_3_28,test_3_29,test_3_30,test_3_31,test_3_32,test_3_33,test_3_34,test_3_35,trivial⟩
theorem certified_999 : checkChain 999 3696 (cellsFor 999)=true := by
  change checkChain 999 _ [⟨3696,(some 946176),(some 824),0⟩,⟨949873,(some 59367),(some 994),0⟩,⟨1009241,(some 8073920),(some 994),4⟩,⟨9083162,none,none,1073741820⟩]=true
  simp only [checkChain,cell_0,cell_1,cell_2,cell_3]
  decide
