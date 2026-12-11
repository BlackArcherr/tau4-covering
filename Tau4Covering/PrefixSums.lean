module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Tau4Covering

open Finset

/-- Prefix averages of a decreasing nonnegative sequence decrease. -/
theorem prefix_average (f : ℕ → ℕ) (hf : Antitone f) {a b : ℕ} (h : a ≤ b) :
    a*(∑ i ∈ range b, f i) ≤ b*(∑ i ∈ range a, f i) := by
  have eq := sum_const_nat (s := range a) (f := fun _ => f a) (m := f a) (fun _ _ => rfl)
  rw [card_range] at eq
  have low : a*f a ≤ ∑ j ∈ range a, f j := by
    rw [← eq]; exact sum_le_sum (fun j hj => hf (mem_range.mp hj).le)
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    have step := (Nat.mul_le_mul_left a (hf hb)).trans low
    rw [sum_range_succ,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih step

end Tau4Covering
