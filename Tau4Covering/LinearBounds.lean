module

public import Mathlib.Data.Nat.Choose.Bounds

/-! # Binomial estimates in the linear range of the extremal problem -/

@[expose] public section

namespace Tau4Covering

theorem central_choose_lower (s : ℕ) : 2^s ≤ (2*s).choose s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show 2*(s+1) = 2*s+1+1 by omega, Nat.choose_succ_succ', Nat.choose_symm_half, pow_succ]
    have h : (2*s).choose s ≤ (2*s+1).choose s := Nat.choose_le_succ (2*s) s
    omega

private theorem poly_step {k : ℕ} (hk : 1000 ≤ k) : (k+1)^14 ≤ 2*k^14 := by
  have h := Nat.pow_le_pow_left (show 1000*(k+1) ≤ 1001*k by omega) 14
  rw [Nat.mul_pow, Nat.mul_pow] at h
  have c := Nat.mul_le_mul_right (k^14) (show (1001:ℕ)^14 ≤ 2*1000^14 by decide)
  rw [Nat.mul_assoc] at c
  omega

set_option exponentiation.threshold 1100 in
private theorem power_dominates_poly {k : ℕ} (hk : 1000 ≤ k) :
    20000 * (12*k)^14 < 2^(k-4) := by
  induction k, hk using Nat.le_induction with
  | base => exact lt_of_lt_of_le (b := 2^240) (by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 240 ≤ 1000-4 by decide))
  | succ k hk ih =>
    have step := Nat.mul_le_mul_left (20000*12^14) (poly_step hk)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at ih ⊢
    rw [show k+1-4 = (k-4)+1 by omega, pow_succ]
    calc
      _ ≤ (20000*12^14)*(2*k^14) := step
      _ = ((20000*12^14)*k^14)*2 := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem choose_lower_shift {b r : ℕ} (hr : 1 ≤ r) (hb : 2*r-1 ≤ b) :
    2^(r-1) ≤ b.choose r := by
  have ha := Nat.choose_le_choose (r-1) (show 2*(r-1) ≤ 2*r-1 by omega)
  have he := Nat.choose_symm_of_eq_add (n := 2*r-1) (a := r-1) (b := r) (by omega)
  exact (central_choose_lower _).trans (ha.trans (he ▸ Nat.choose_le_choose r hb))

/-- The two small-core comparisons in B.2(ii–iii), valid for all parameters. -/
theorem linear_stability_size_bounds {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    20000*(n-k+13).choose 14 < (n-1-k).choose (k-1) ∧
    (n-k+13).choose 14 < (n-1-k-3).choose (k-4) := by
  have hp := (Nat.choose_le_pow (n-k+13) 14).trans
    (Nat.pow_le_pow_left (show n-k+13 ≤ 12*k by omega) 14)
  have h2 := (Nat.mul_le_mul_left 20000 hp).trans_lt (power_dominates_poly hk)
  have hU := choose_lower_shift (r := k-1) (b := n-1-k) (by omega) (by omega)
  have hE := (central_choose_lower (k-4)).trans
    (Nat.choose_le_choose (k-4) (show 2*(k-4) ≤ n-1-k-3 by omega))
  have hpow : 2^(k-4) ≤ 2^(k-1-1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨h2.trans_le (hpow.trans hU), by omega⟩

theorem linear_budget_bounds {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    2000*(n-k+13).choose 14 < (n-1-k).choose (k-1) ∧
    (n-k+13).choose 14 < (n-1-k-3).choose (k-4) := by
  obtain ⟨hu,he⟩ := linear_stability_size_bounds hk hn hmax
  exact ⟨by omega,he⟩

theorem choose_ratio_iter {a r c z : ℕ} (hra : r ≤ a) (hmax : a+z ≤ (c+1)*r) (i : ℕ)
    (hi : i ≤ z) : (c+1)^i * a.choose r ≤ c^i * (a+i).choose r := by
  induction i with
  | zero => simp
  | succ i ih =>
    let w := a+i+1
    have h := Nat.choose_mul_succ_eq (a+i) r
    have hc : (c+1)*(w-r) ≤ c*w := by
      have hw : w ≤ (c+1)*r := by dsimp [w]; omega
      rw [Nat.mul_sub, Nat.add_mul, Nat.one_mul]; omega
    have step : (c+1) * (a+i).choose r ≤ c * w.choose r := by
      apply Nat.le_of_mul_le_mul_right (c := w-r) _ (by dsimp [w]; omega)
      calc
        _ = (a+i).choose r * ((c+1)*(w-r)) := by ac_rfl
        _ ≤ (a+i).choose r * (c*w) := Nat.mul_le_mul_left _ hc
        _ = c * ((a+i).choose r * w) := by ac_rfl
        _ = _ := by dsimp [w]; rw [h]; ac_rfl
    rw [pow_succ, pow_succ]
    calc
      _ = (c+1) * ((c+1)^i * a.choose r) := by ac_rfl
      _ ≤ (c+1) * (c^i * (a+i).choose r) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = c^i * ((c+1) * (a+i).choose r) := by ac_rfl
      _ ≤ c^i * (c * w.choose r) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [Nat.mul_assoc]; rfl

/-- Adding thirteen ambient points more than compensates for the three-block
union bound and the polynomial core budget in B.2(i). -/
theorem linear_budget_gap {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    3*(n-k).choose (k-1) + (n-k+13).choose 14 < (n-k+13).choose (k-1) := by
  have h := choose_ratio_iter (c := 11) (z := 13) (a := n-k) (r := k-1) (by omega) (by omega) 13 (by decide)
  have hp := (linear_budget_bounds hk hn hmax).1.trans_le
    (Nat.choose_le_choose (k-1) (show n-1-k ≤ n-k by omega))
  simp only [Nat.reduceAdd] at h
  omega

theorem linear_shadow_margin {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    7501*(n-k).choose (k-1) + 2500*(n-k+13).choose 14 < 2500*(n-k+13).choose (k-1) := by
  have h := choose_ratio_iter (c := 11) (z := 13) (a := n-k) (r := k-1) (by omega) (by omega) 13 (by decide)
  have hp := (linear_stability_size_bounds hk hn hmax).1.trans_le
    (Nat.choose_le_choose (k-1) (show n-1-k ≤ n-k by omega))
  simp only [Nat.reduceAdd] at h
  omega

private theorem numeric_top_ratio {k : ℕ} (hk : 200 ≤ k) :
    (144*k)*12^(k-2) < 13^(k-2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-2 = k-2+1 by omega, pow_succ, pow_succ]
    calc
      _ = (144*(k+1)*12)*12^(k-2) := by ac_rfl
      _ ≤ (144*k*13)*12^(k-2) := Nat.mul_le_mul_right _ (by omega)
      _ = (144*k*12^(k-2))*13 := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- The deficit forced by the maximum-degree point in the final colex layer
already exceeds the FOT deficit throughout the linear range. -/
theorem linear_top_margin {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    (12*n)*(n-k).choose (k-1) < (n-2).choose (k-1) := by
  let X := (n-k).choose (k-1)
  have hc : 0 < X := Nat.choose_pos (by omega)
  have h := choose_ratio_iter (c := 12) (z := k-2) (a := n-k) (r := k-1)
    (by omega) (by omega) (k-2) le_rfl
  rw [show n-k+(k-2) = n-2 by omega] at h
  have hp := numeric_top_ratio (show 200 ≤ k by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 12^(k-2))
  calc
    _ = ((12*n)*12^(k-2))*X := by dsimp [X]; ac_rfl
    _ ≤ ((144*k)*12^(k-2))*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ < 13^(k-2)*X := Nat.mul_lt_mul_of_pos_right hp hc
    _ ≤ _ := h

theorem linear_top_gap {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    (9*n)*(n-k).choose (k-1) < (n-2).choose (k-1) :=
  (Nat.mul_le_mul_right _ (show 9*n ≤ 12*n by omega)).trans_lt (linear_top_margin hk hn hmax)

end Tau4Covering
