module

public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring

/-! # Binomial estimates by adding or removing blocks of points -/

@[expose] public section

namespace Tau4Covering

theorem choose_grow (a h r : ℕ) (hr : 0 < r) :
    a.choose r + h*a.choose (r-1) ≤ (a+h).choose r := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hp := Nat.choose_succ_succ' (a+h) (r-1)
    rw [show r-1+1=r by omega] at hp
    have := Nat.choose_le_choose (r-1) (by omega : a ≤ a+h)
    rw [show a+(h+1)=a+h+1 by omega,hp,Nat.add_mul,Nat.one_mul]; omega

theorem choose_drop (a h r : ℕ) (hh : h ≤ a) (hr : 0 < r) :
    a.choose r ≤ (a-h).choose r + h*(a-1).choose (r-1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh' := ih (by omega)
    have hp := Nat.choose_succ_succ' (a-h-1) (r-1)
    rw [show a-h-1+1=a-h by omega,show r-1+1=r by omega] at hp
    have := Nat.choose_le_choose (r-1) (by omega : a-h-1 ≤ a-1)
    rw [Nat.add_mul,Nat.one_mul,show a-(h+1)=a-h-1 by omega]; omega

/-- Deleting h points loses at most one half of the uniform layer when
2hr ≤ a. -/
theorem choose_keep_half {a h r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hh : h ≤ a)
    (hcost : 2*h*r ≤ a) : a.choose r ≤ 2*(a-h).choose r := by
  have ht := Nat.add_one_mul_choose_eq (a-1) (r-1)
  rw [show a-1+1=a by omega,show r-1+1=r by omega] at ht
  have hc : 2*(h*(a-1).choose (r-1)) ≤ a.choose r := by
    apply Nat.le_of_mul_le_mul_right (c := a) _ (by omega)
    calc
      _ = 2*h*(a*(a-1).choose (r-1)) := by ac_rfl
      _ = (2*h*r)*a.choose r := by rw [ht]; ac_rfl
      _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (a.choose r) hcost
  have := choose_drop a h r hh hr
  omega

/-- Clearing denominators in the first two terms of Vandermonde's formula. -/
theorem choose_factor_step {a h r p q : ℕ} (hr : 0 < r) (hra : r ≤ a)
    (hcost : p*(a+1-r) ≤ q*h*r) :
    (q+p)*a.choose r ≤ q*(a+h).choose r := by
  have eq := Nat.choose_succ_right_eq a (r-1)
  rw [show r-1+1=r by omega,show a-(r-1)=a+1-r by omega] at eq
  have grow := Nat.mul_le_mul_left q (choose_grow a h r hr)
  have hc : p*a.choose r ≤ q*(h*a.choose (r-1)) := by
    apply Nat.le_of_mul_le_mul_right (c := a+1-r) _ (by omega)
    calc
      _ = (p*(a+1-r))*a.choose r := by ac_rfl
      _ ≤ (q*h*r)*a.choose r := Nat.mul_le_mul_right _ hcost
      _ = q*h*(a.choose r*r) := by ac_rfl
      _ = _ := by rw [eq]; ac_rfl
  rw [Nat.add_mul]; rw [Nat.mul_add] at grow; omega

/-- Repeated use of the half-loss estimate. -/
theorem choose_keep_blocks {a h r : ℕ} (q : ℕ) (hr : 0 < r) (room : q*h+r ≤ a)
    (hcost : 2*h*r ≤ a-(q-1)*h) :
    a.choose r ≤ 2^q*(a-q*h).choose r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_sub_one] at hcost
    have hmono : (q-1)*h ≤ q*h := Nat.mul_le_mul_right h (by omega)
    have hroom : q*h+r ≤ a := by rw [Nat.add_mul,Nat.one_mul] at room; omega
    have hquo := ih hroom (by omega)
    by_cases hz : 0 < h
    · have hlast := choose_keep_half (a := a-q*h) (h := h) hr (by omega)
        (by rw [Nat.add_mul,Nat.one_mul] at room; omega) hcost
      have hh := Nat.mul_le_mul_left (2^q) hlast
      rw [pow_succ,Nat.add_mul,Nat.one_mul,show a-(q*h+h)=a-q*h-h by omega,Nat.mul_assoc]
      exact hquo.trans hh
    · have he : h=0 := by omega
      subst h; simp only [Nat.mul_zero,Nat.sub_zero]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

end Tau4Covering
