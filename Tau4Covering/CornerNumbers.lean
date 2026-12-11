module

public import Tau4Covering.DefectNumbers
public import Tau4Covering.WindowPolynomials
public import Tau4Covering.NewtonStream

/-! # Exact rounding intervals for the four ratios reported at k=1000, n=12000 -/

@[expose] public section

namespace Tau4Covering
open Finset Newton

def fastBoxCount (v r : ℕ) (ws : List ℕ) : ℕ :=
  ((box v r ws).map (fun t => t.coefficient*(fastChoose t.offset t.degree : ℤ))).sum.toNat

theorem fastBoxCount_correct {v r : ℕ} (ws : List ℕ) (room : ws.sum≤v) :
    fastBoxCount v r ws=boxCount v r ws := by
  have eq := eval_box ws v r 0 room
  simp only [eval,Nat.zero_add] at eq
  simp only [fastBoxCount,fastChoose_correct,eq,Int.toNat_natCast]

/-- A ratio given by a numerator and positive denominator rounds to h/100,
strictly between the two adjacent half-hundredths. -/
def RoundsTo (num den h : ℕ) := (2*h-1)*den<200*num ∧ 200*num<(2*h+1)*den

private def quickTail (v k : ℕ) := fastChoose (v-1) (k-3)-fastChoose (v-k) (k-3)
private def quickBudget (v k : ℕ) :=
  10*(fastBoxCount v (k-2) [k-1,k-1]+fastBoxCount v (k-2) [k,k-1]+fastBoxCount v (k-2) [k,k]-3*quickTail v k)+
    fastChoose v (k-4)
private def quickGap (v k c : ℕ) :=
  fastBoxCount (v+c) (k-1) [c-1,k-15,k-15]-
    min (fastBoxCount (v+c) (k-1) [c,c]) (c^2*k*fastChoose (v+c-3) (k-4))

private theorem budget_correct (v k : ℕ) (hk : 3≤k) (room : 2*k≤v) :
    quickBudget v k=10*(boxCount v (k-2) [k-1,k-1]+boxCount v (k-2) [k,k-1]+pointLoss v k-3*referenceTail v k)+v.choose (k-4) := by
  simp only [quickBudget,quickTail,referenceTail,pointLoss,fastChoose_correct]
  rw [fastBoxCount_correct _ (by simp; omega),fastBoxCount_correct _ (by simp; omega),fastBoxCount_correct _ (by simp; omega)]

private theorem gap_correct {v k c : ℕ} (h : 2≤c) (cK : c≤k) (room : 2*k≤v) :
    quickGap v k c=gain v k c-tailBound v k c := by
  simp only [quickGap,gain,tailBound,show c≠0 by omega,show c≠1 by omega,ite_false,fastChoose_correct]
  rw [fastBoxCount_correct _ (by simp; omega),fastBoxCount_correct _ (by simp; omega)]

private def fastData (k v : ℕ) :=
  RoundsTo (10*fastBoxCount v (k-1) [k-5,5,k]) (quickBudget v k) 139 ∧
  RoundsTo (10*(∑ i ∈ range 8,fastBoxCount (v-(i+1)) (k-2) [k-8,k-8])) (quickBudget v k) 196 ∧
  RoundsTo (quickGap v k 2) (fastBoxCount v (k-2) [k,k]) 74 ∧
  RoundsTo (quickGap v k 3) (fastBoxCount v (k-2) [k,k]) 149 ∧
  ∀ i : Fin 13,quickGap v k 3 ≤ quickGap v k (i.val+3)

def cornerData (k v : ℕ) : Prop :=
  let B₁₀ := 10*(boxCount v (k-2) [k-1,k-1]+boxCount v (k-2) [k,k-1]+pointLoss v k-3*referenceTail v k)+v.choose (k-4)
  let D := pointLoss v k
  let gap := fun c => gain v k c-tailBound v k c
  RoundsTo (10*boxCount v (k-1) [k-5,5,k]) B₁₀ 139 ∧
    RoundsTo (10*(∑ i ∈ range 8,boxCount (v-(i+1)) (k-2) [k-8,k-8])) B₁₀ 196 ∧
    RoundsTo (gap 2) D 74 ∧ RoundsTo (gap 3) D 149 ∧
    ∀ c, 3≤c → c≤15 → gap 3≤gap c

private theorem from_fast {k v : ℕ} (hk : 16≤k) (room : 2*k+8≤v) (good : fastData k v) : cornerData k v := by
  obtain ⟨p,q,d₂,d₃,all⟩ := good
  unfold cornerData; dsimp only
  rw [budget_correct v k (by omega) (by omega)] at p q
  rw [fastBoxCount_correct _ (by simp; omega)] at p
  have prices : (∑ i ∈ range 8,fastBoxCount (v-(i+1)) (k-2) [k-8,k-8])=
      ∑ i ∈ range 8,boxCount (v-(i+1)) (k-2) [k-8,k-8] := by
    apply sum_congr rfl; intro i hi; exact fastBoxCount_correct _ (by simp; have := mem_range.mp hi; omega)
  rw [prices] at q
  have den : fastBoxCount v (k-2) [k,k]=pointLoss v k := fastBoxCount_correct _ (by simp; omega)
  rw [den,gap_correct (by decide : 2≤2) (by omega : 2≤k) (by omega : 2*k≤v)] at d₂
  rw [den,gap_correct (by decide : 2≤3) (by omega : 3≤k) (by omega : 2*k≤v)] at d₃
  refine ⟨p,q,d₂,d₃,?_⟩
  intro c lo hi
  have m := all ⟨c-3,by omega⟩
  simp only [show c-3+3=c by omega] at m
  rwa [gap_correct (by decide : 2≤3) (by omega : 3≤k) (by omega : 2*k≤v),
    gap_correct (by omega : 2≤c) (by omega : c≤k) (by omega : 2*k≤v)] at m

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem prices_numeric : fastData 1000 10999 := by
  unfold fastData RoundsTo; decide +kernel

/-- At n=12000 the primary P1 and Q ratios round to 1.39 and 1.96,
and the N1 and minimum N2 ratios round to 0.74 and 1.49. -/
theorem corner_ratios : cornerData 1000 10999 := from_fast (by decide) (by decide) prices_numeric

/-- The two five-place roundings in the discussion following Example 9.2. -/
def firstRatio (k h : ℕ) : Prop :=
  let v := 11*k-1
  let den := 10*(boxCount v (k-2) [k-1,k-1]+boxCount v (k-2) [k,k-1]+pointLoss v k-3*referenceTail v k)+v.choose (k-4)
  let num := 10*boxCount v (k-1) [k-5,5,k]
  (2*h-1)*den < 200000*num ∧ 200000*num < (2*h+1)*den

private theorem firstRatio_of_fast {k h : ℕ} (hk : 5≤k)
    (test : let v := 11*k-1
            let num := 10*fastBoxCount v (k-1) [k-5,5,k]
            (2*h-1)*quickBudget v k < 200000*num ∧ 200000*num < (2*h+1)*quickBudget v k) :
    firstRatio k h := by
  dsimp only at test
  rw [budget_correct _ _ (by omega) (by omega),fastBoxCount_correct _ (by simp; omega)] at test
  exact test

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32768 in
theorem first_ratio_roundings : firstRatio 1000 138988 ∧ firstRatio 3000 138959 := by
  constructor <;> apply firstRatio_of_fast (by decide) <;> decide +kernel

end Tau4Covering
