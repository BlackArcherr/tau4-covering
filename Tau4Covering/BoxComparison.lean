module

public import Tau4Covering.BoxCount
public import Tau4Covering.BoxBranching
public import Tau4Covering.BinomialSteps
public import Tau4Covering.PrefixSums
import Mathlib.Tactic.Ring

/-! # Relative estimates for counting boxes -/

@[expose] public section

namespace Tau4Covering

open Finset

/-- Lift a comparison of individual binomial terms to a comparison of boxes. -/
theorem box_compare_terms (ms : List ℕ) (v w t p q : ℕ)
    (h : ∀ j ≤ ms.sum, p*(v-j).choose t ≤ q*(w-j).choose t) :
    p*boxCount v (t+ms.length) ms ≤ q*boxCount w (t+ms.length) ms := by
  induction ms generalizing v w with
  | nil => simpa using h 0 (by simp)
  | cons a ms ih =>
    simp only [List.length_cons,show t+(ms.length+1)=t+ms.length+1 by omega,box_succ,mul_sum]
    apply sum_le_sum
    intro i hi
    apply ih
    intro j hj
    have hh := h (i+1+j) (by have := mem_range.mp hi; simp only [List.sum_cons]; omega)
    simpa only [Nat.sub_sub] using hh

/-- Removing at most eight free ground points costs at most h/9 of a box
when there are at least 9t points outside the blocks. -/
theorem box_delete (ms : List ℕ) {v h t : ℕ} (ht : 0 < t) (hh : h ≤ 9)
    (hv : 9*t+ms.sum ≤ v) :
    (9-h)*boxCount v (t+ms.length) ms ≤ 9*boxCount (v-h) (t+ms.length) ms := by
  apply box_compare_terms
  intro j hj
  let s := v-j
  have hs : 9*t ≤ s := by dsimp [s]; omega
  have hb := choose_drop s h t (by omega) ht
  have eq := Nat.add_one_mul_choose_eq (s-1) (t-1)
  rw [show s-1+1=s by omega,show t-1+1=t by omega] at eq
  have price : 9*(s-1).choose (t-1) ≤ s.choose t := by
    apply Nat.le_of_mul_le_mul_right (c := t) _ ht
    calc
      _ = (9*t)*(s-1).choose (t-1) := by ac_rfl
      _ ≤ s*(s-1).choose (t-1) := Nat.mul_le_mul_right _ hs
      _ = _ := eq
  have cost := Nat.mul_le_mul_left h price
  have scaled := Nat.mul_le_mul_left 9 hb
  rw [Nat.mul_add,show 9*(h*(s-1).choose (t-1))=h*(9*(s-1).choose (t-1)) by ac_rfl] at scaled
  have eq' : (9-h)*s.choose t+h*s.choose t=9*s.choose t := by rw [← Nat.add_mul,Nat.sub_add_cancel hh]
  rw [show v-h-j=s-h by dsimp [s]; omega]
  change (9-h)*s.choose t ≤ _
  omega

theorem box_shrink_head {a b : ℕ} (h : a ≤ b) (v r : ℕ) (ms : List ℕ) :
    a*boxCount v r (b::ms) ≤ b*boxCount v r (a::ms) := by
  cases r with
  | zero => simp
  | succ r =>
    rw [box_succ,box_succ]
    exact prefix_average _ (fun i j hij => box_mono_ground (Nat.sub_le_sub_left (by omega) v) r ms) h

theorem box_shrink_two {a b : ℕ} (h : a ≤ b) (v r : ℕ) :
    a^2*boxCount v r [b,b] ≤ b^2*boxCount v r [a,a] := by
  have h₁ := box_shrink_head h v r [b]
  have h₂ := box_shrink_head h v r [a]
  rw [box_perm (List.Perm.swap a b []) r v] at h₂
  calc
    _ = a*(a*boxCount v r [b,b]) := by ring
    _ ≤ a*(b*boxCount v r [a,b]) := Nat.mul_le_mul_left _ h₁
    _ = b*(a*boxCount v r [a,b]) := by ac_rfl
    _ ≤ b*(b*boxCount v r [a,a]) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

/-- Balancing two block sizes at fixed sum increases the number of transversals. -/
theorem box_balance_step {a b : ℕ} (hab : a ≤ b) (ms : List ℕ) (v r : ℕ) :
    boxCount v r (a::(b+1)::ms) ≤ boxCount v r ((a+1)::b::ms) := by
  cases r with
  | zero => simp
  | succ r =>
    have one (w : ℕ) (xs : List ℕ) : boxCount w (r+1) (1::xs) = boxCount (w-1) r xs := by simp [box_succ]
    have h₁ := box_split v (r+1) b 1 (a::ms)
    have h₂ := box_split v (r+1) a 1 (b::ms)
    rw [one,box_perm (List.Perm.swap a (b+1) ms) (r+1) v,
      box_perm (List.Perm.swap a b ms) (r+1) v] at h₁
    rw [one] at h₂
    have h₃ := box_mono_ground (Nat.sub_le_sub_right (Nat.sub_le_sub_left hab v) 1) r (a::ms)
    have refls (xs : List ℕ) : List.Forall₂ (· ≤ ·) xs xs := by
      induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .cons le_rfl ih
    have h₄ := box_mono_blocks (v-a-1) r (.cons hab (refls ms))
    omega

theorem box_single (v r m : ℕ) (hm : m ≤ v) :
    boxCount v r [m] = v.choose r-(v-m).choose r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [box_succ]
    simp only [box_nil]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih (by omega)]
      have eq := Nat.choose_succ_succ' (v-(m+1)) r
      rw [show v-(m+1)+1=v-m by omega] at eq
      have hh := Nat.choose_le_choose (r+1) (Nat.sub_le v m)
      omega

theorem box_one (v r : ℕ) (ms : List ℕ) :
    boxCount v (r+1) (1::ms) = boxCount (v-1) r ms := by simp [box_succ]

theorem box_balance {a b s : ℕ} (hs : s ≤ a) (hab : a ≤ b) (v r : ℕ) (ms : List ℕ) :
    boxCount v r (s::(a+b-s)::ms) ≤ boxCount v r (a::b::ms) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hs
  subst a
  induction j generalizing b with
  | zero => simp
  | succ j ih =>
    have h := ih (b := b+1) (by omega) (by omega)
    have step := box_balance_step (by omega : s+j ≤ b) ms v r
    rw [show s+j+(b+1)-s=s+(j+1)+b-s by omega] at h
    exact h.trans step

end Tau4Covering
