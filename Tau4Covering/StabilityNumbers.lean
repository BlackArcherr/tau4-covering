module

public import Tau4Covering.LongBudget
public import Tau4Covering.SharpExtraEdge
import Mathlib.Tactic.Ring

/-! # Binomial margins used in the long-range stability theorem -/

@[expose] public section

namespace Tau4Covering
open Finset

private theorem geometric_sum {f : ℕ → ℕ} (h : ∀ i < 40, 10*f i ≤ 11*f (i+1)) :
    9*f 0 ≤ ∑ i ∈ range 40, f (i+1) := by
  have powBound (j : ℕ) (hj : j ≤ 40) : 10^j*f 0 ≤ 11^j*f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        _ = 10*(10^j*f 0) := by rw [pow_succ]; ring
        _ ≤ 10*(11^j*f j) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = 11^j*(10*f j) := by ring
        _ ≤ 11^j*(11*f (j+1)) := Nat.mul_le_mul_left _ (h j (by omega))
        _ = _ := by rw [pow_succ]; ring
  let weight (i : ℕ) := 10^(i+1)*11^(39-i)
  have weighted (i : ℕ) (hi : i ∈ range 40) : weight i*f 0 ≤ 11^40*f (i+1) := by
    have low := Nat.mul_le_mul_left (11^(39-i)) (powBound (i+1) (by have := mem_range.mp hi; omega))
    have e : 11^(39-i)*11^(i+1) = (11:ℕ)^40 := by rw [← pow_add]; congr 1; have := mem_range.mp hi; omega
    simpa only [weight,← Nat.mul_assoc,Nat.mul_comm (11^(39-i)) (10^(i+1)),e] using low
  have total := sum_le_sum weighted
  rw [← sum_mul,← mul_sum] at total
  have coeff : 9*(11:ℕ)^40 ≤ ∑ i ∈ range 40, weight i := by decide
  apply Nat.le_of_mul_le_mul_left (c := 11^40) _ (by decide)
  calc _ = (9*11^40)*f 0 := by ring
       _ ≤ _ := (Nat.mul_le_mul_right _ coeff).trans total

theorem stability_tail_bounds {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    9*(v-1).choose (k-4) ≤ referenceTail v k ∧
    100*(v-k).choose (k-4) ≤ referenceTail v k := by
  let f (i : ℕ) := (v-1-i).choose (k-4)
  have step (i : ℕ) (hi : i < 40) : 10*f i ≤ 11*f (i+1) := by
    let s := v-1-i
    have hh := Nat.choose_mul_succ_eq (s-1) (k-4)
    rw [show s-1+1=s by dsimp [s]; omega] at hh
    change 10*s.choose (k-4) ≤ 11*(v-1-(i+1)).choose (k-4)
    rw [show v-1-(i+1)=s-1 by dsimp [s]; omega]
    apply Nat.le_of_mul_le_mul_right (c := s) _ (by dsimp [s]; omega)
    rw [Nat.mul_assoc 11,hh]
    have hs : 10*s ≤ 11*(s-(k-4)) := by dsimp [s]; omega
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right (s.choose (k-4)) hs
  have part (m : ℕ) (hm : m ≤ k-1) : (∑ i ∈ range m, f (i+1)) ≤ referenceTail v k := by
    have h := box_mono_blocks (v-1) (k-3) (List.Forall₂.cons hm .nil)
    rw [box_single (v-1) (k-3) (k-1) (by omega),show v-1-(k-1)=v-k by omega] at h
    conv_lhs at h => rw [show k-3=k-4+1 by omega,box_succ]
    simpa only [f,box_nil,referenceTail] using h
  refine ⟨(geometric_sum step).trans (part 40 (by omega)),?_⟩
  have h := sum_le_sum (s := range 100) (f := fun _ => (v-k).choose (k-4)) (g := fun i => f (i+1))
    (fun i hi => Nat.choose_le_choose (k-4) (by have := mem_range.mp hi; omega : v-k ≤ v-1-(i+1)))
  rw [sum_const_nat (fun _ _ => rfl),card_range] at h
  exact h.trans (part 100 (by omega))

theorem sharp_loss_near {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    referenceTail v k ≤ boxCount (v-2) (k-3) [k-1]+(v-1).choose (k-4) := by
  rw [referenceTail,box_single _ _ _ (by omega),show v-2-(k-1)=v-k-1 by omega]
  have h := Nat.choose_succ_succ' (v-2) (k-4)
  rw [show v-2+1=v-1 by omega,show k-4+1=k-3 by omega] at h
  have low := Nat.choose_le_choose (k-3) (Nat.sub_le (v-k) 1)
  have high := Nat.choose_le_choose (k-4) (show v-2 ≤ v-1 by omega)
  omega

/-- The factor 0.0004 U in the linear branch is at least 0.0008 T. -/
theorem twice_tail_le_layer {k v : ℕ} (hk : 7 ≤ k) (hv : 2*k-3 ≤ v) :
    2*referenceTail v k ≤ v.choose (k-1) := by
  let a := v-1
  let j := k-3
  have h₁ := Nat.choose_le_succ_of_lt_half_left (r := j) (n := a) (by dsimp [j,a]; omega)
  have h₂ : a.choose j ≤ a.choose (j+2) := by
    by_cases h : a=2*j+2
    · exact (Nat.choose_symm_of_eq_add (by omega : a=j+(j+2))).le
    by_cases he : a=2*j+3
    · have eq := Nat.choose_symm_of_eq_add (by omega : a=(j+1)+(j+2))
      omega
    exact h₁.trans (Nat.choose_le_succ_of_lt_half_left (by dsimp [j,a] at *; omega))
  have pas := Nat.choose_succ_succ' a (j+1)
  change 2*(a.choose j-(v-k).choose j) ≤ v.choose (k-1)
  rw [show a+1=v by dsimp [a]; omega,show j+1+1=k-1 by dsimp [j]; omega] at pas
  rw [show j+2=k-1 by dsimp [j]; omega] at h₂
  omega

end Tau4Covering
