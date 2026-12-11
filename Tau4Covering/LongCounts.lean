module

public import Tau4Covering.BoxComparison
public import Tau4Covering.ShortRows
public import Tau4Covering.ReferenceCount
import Mathlib.Tactic.Ring

/-! # The structural budget and the numerical tests P1, P2 and Q -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- D₁ of the manuscript, on the ground left after one k-edge has been removed. -/
def pointLoss (v k : ℕ) := boxCount v (k-2) [k,k]

def referenceTail (v k : ℕ) := (v-1).choose (k-3) - (v-k).choose (k-3)

theorem shrink_scale {k v a b : ℕ} (hk : 1000 ≤ k) (ha : k-15 ≤ a) (hb : k-15 ≤ b) :
    97*pointLoss v k ≤ 100*boxCount v (k-2) [a,b] := by
  let d := k-15
  have num : 97*k^2 ≤ 100*d^2 := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hk
    dsimp [d]; rw [show 1000+z-15=985+z by omega]; ring_nf; omega
  have hh := box_shrink_two (Nat.sub_le k 15) v (k-2)
  have hlo := box_mono_blocks v (k-2) (List.Forall₂.cons ha (.cons hb .nil))
  apply Nat.le_of_mul_le_mul_left (c := k^2) _ (Nat.pow_pos (by omega))
  calc
    _ = (97*k^2)*pointLoss v k := by ac_rfl
    _ ≤ (100*d^2)*pointLoss v k := Nat.mul_le_mul_right _ num
    _ = 100*(d^2*pointLoss v k) := by ac_rfl
    _ ≤ 100*(k^2*boxCount v (k-2) [d,d]) := Nat.mul_le_mul_left _ hh
    _ ≤ 100*(k^2*boxCount v (k-2) [a,b]) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlo)
    _ = _ := by ac_rfl

/-- A row of the shortened comparison box relative to D₁. -/
theorem long_row_lower {v k h a b : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (hh : h ≤ 9)
    (ha : k-15 ≤ a) (hb : k-15 ≤ b) :
    97*((9-h)*pointLoss v k) ≤ 900*boxCount (v-h) (k-2) [a,b] := by
  have hdel := box_delete [k,k] (t := k-4) (v := v) (by omega) hh (by simp; omega)
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd] at hdel
  rw [show k-4+2=k-2 by omega] at hdel
  have hsh := shrink_scale (v := v-h) hk ha hb
  calc
    _ ≤ 97*(9*pointLoss (v-h) k) := Nat.mul_le_mul_left 97 hdel
    _ = 9*(97*pointLoss (v-h) k) := by ac_rfl
    _ ≤ 9*(100*boxCount (v-h) (k-2) [a,b]) := Nat.mul_le_mul_left _ hsh
    _ = _ := by ring

/-- P1. A pair with intersection size between five and k-5 already consumes
the full structural budget. -/
theorem medium_intersection_price {v k a : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v)
    (ha : 5 ≤ a) (hb : 5 ≤ k-a) :
    3*pointLoss v k ≤ boxCount v (k-1) [k-a,a,k] := by
  have step (i : ℕ) (hi : i ∈ range 5) := long_row_lower (v := v) (h := i+1) hk hv
    (by have := mem_range.mp hi; omega) (by omega : k-15 ≤ k-5) (Nat.sub_le k 15)
  have hsum := sum_le_sum step
  rw [← mul_sum,← mul_sum,← sum_mul] at hsum
  have hc : ∑ i ∈ range 5, (9-(i+1)) = 30 := by decide
  rw [hc] at hsum
  have he : boxCount v (k-1) [5,k-5,k] =
      ∑ i ∈ range 5, boxCount (v-(i+1)) (k-2) [k-5,k] := by
    conv_lhs => rw [show k-1=(k-2)+1 by omega,box_succ]
  rw [← he] at hsum
  have hp : 3*pointLoss v k ≤ boxCount v (k-1) [5,k-5,k] := by omega
  rcases le_total (k-a) a with h | h
  · have hh := box_balance hb h v (k-1) [k]
    rw [show k-a+a-5=k-5 by omega] at hh
    exact hp.trans hh
  · have hh := box_balance ha h v (k-1) [k]
    rw [show a+(k-a)-5=k-5 by omega] at hh
    exact (hp.trans hh).trans_eq (box_perm (List.Perm.swap a (k-a) _).symm _ _)

/-- Q. Eight missing points suffice for the three-block budget. -/
theorem eight_rows_price {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    3*pointLoss v k ≤ ∑ i ∈ range 8, boxCount (v-(i+1)) (k-2) [k-8,k-8] := by
  have step (i : ℕ) (hi : i ∈ range 8) := long_row_lower (v := v) (h := i+1) hk hv
    (by have := mem_range.mp hi; omega) (by omega : k-15 ≤ k-8) (by omega : k-15 ≤ k-8)
  have h := sum_le_sum step
  rw [← mul_sum,← mul_sum,← sum_mul,show (∑ i ∈ range 8, (9-(i+1))) = 36 by decide] at h
  omega

/-- P2 only needs its last eight rows. -/
theorem short_rows_price {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    3*pointLoss v k ≤ 8*boxCount (v-4) (k-2) [k-11,k] := by
  have hh := long_row_lower (v := v) (h := 4) hk hv (by decide)
    (by omega : k-15 ≤ k-11) (Nat.sub_le k 15)
  omega

theorem reference_tail_floor {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    4*(v-1).choose (k-4) ≤ referenceTail v k := by
  have hT := box_single (v-1) (k-3) (k-1) (by omega)
  rw [show v-1-(k-1)=v-k by omega] at hT
  have h8 := box_mono_blocks (v-1) (k-3) (List.Forall₂.cons (show 8 ≤ k-1 by omega) .nil)
  conv_lhs at h8 => rw [show k-3=k-4+1 by omega,box_succ]
  simp only [box_nil] at h8
  have row (i : ℕ) (hi : i ∈ range 8) :
      (9-(i+1))*(v-1).choose (k-4) ≤ 9*(v-1-(i+1)).choose (k-4) := by
    simpa using box_delete [] (v := v-1) (t := k-4) (by omega) (show i+1 ≤ 9 by have := mem_range.mp hi; omega) (by simp; omega)
  have sum := sum_le_sum row
  rw [← sum_mul,← mul_sum,show (∑ i ∈ range 8, (9-(i+1))) = 36 by decide] at sum
  change _ ≤ (v-1).choose (k-3)-(v-k).choose (k-3)
  omega

/-- The first forty terms already pay for eight copies of C₁. Over these
terms the binomial mass decreases by at most one tenth of the next term. -/
theorem reference_tail_eight {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    8*(v-1).choose (k-4) ≤ referenceTail v k := by
  let t := k-4
  let f (i : ℕ) := (v-1-i).choose t
  have step (i : ℕ) (hi : i < 40) : 10*f i ≤ 11*f (i+1) := by
    let s := v-1-i
    have hh := Nat.choose_mul_succ_eq (s-1) t
    rw [show s-1+1=s by dsimp [s]; omega] at hh
    change 10*s.choose t ≤ 11*(v-1-(i+1)).choose t
    rw [show v-1-(i+1)=s-1 by dsimp [s]; omega]
    apply Nat.le_of_mul_le_mul_right (c := s) _ (by dsimp [s]; omega)
    rw [Nat.mul_assoc 11,hh]
    have hs : 10*s ≤ 11*(s-t) := by dsimp [s,t]; omega
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_right (s.choose t) hs
  have tel (j : ℕ) (hj : j ≤ 40) : 10*f 0 ≤ (∑ i ∈ range j, f (i+1)) + 10*f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (by omega)
      have next := step j (by omega)
      rw [sum_range_succ]; omega
  have hc := tel 40 le_rfl
  have low := sum_le_sum (s := range 40) (f := fun _ => f 40) (g := fun j => f (j+1))
    (fun j hj => Nat.choose_le_choose t (by have := mem_range.mp hj; omega : v-1-40 ≤ v-1-(j+1)))
  rw [sum_const_nat (fun _ _ => rfl),card_range] at low
  have hbox := box_mono_blocks (v-1) (k-3) (List.Forall₂.cons (show 40 ≤ k-1 by omega) .nil)
  rw [box_single (v-1) (k-3) (k-1) (by omega),show v-1-(k-1)=v-k by omega] at hbox
  conv_lhs at hbox => rw [show k-3=t+1 by dsimp [t]; omega,box_succ]
  simp only [box_nil] at hbox
  change (∑ i ∈ range 40, f (i+1)) ≤ referenceTail v k at hbox
  change 8*f 0 ≤ referenceTail v k
  omega

end Tau4Covering
