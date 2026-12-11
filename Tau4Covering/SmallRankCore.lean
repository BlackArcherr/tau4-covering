module

public import Tau4Covering.DiversitySharp
public import Tau4Covering.LinearBounds
import Mathlib.Tactic.Ring

/-! # A uniform small-core cut for the archived linear range -/

@[expose] public section

namespace Tau4Covering

private theorem eight_poly {k : ℕ} (hk : 100 ≤ k) :
    20000*(5*k)^8 < 2^(k-4) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have pow := Nat.pow_le_pow_left (show 100*(k+1) ≤ 101*k by omega) 8
    rw [Nat.mul_pow,Nat.mul_pow] at pow
    have coeff := Nat.mul_le_mul_right (k^8) (by decide : (101:ℕ)^8 < 2*100^8).le
    have step : (k+1)^8 ≤ 2*k^8 := by omega
    rw [Nat.mul_pow] at ih ⊢
    rw [show k+1-4=(k-4)+1 by omega,pow_succ]
    calc _ ≤ 20000*(5^8*(2*k^8)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step)
         _ = (20000*(5^8*k^8))*2 := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem small_rank_cut {k n : ℕ} (hk : 100 ≤ k) (lo : 3*k-2 ≤ n) (hi : n ≤ 5*k) :
    20000*(n-k+7).choose 8 < (n-1-k).choose (k-1) ∧
    (n-k+7).choose 8 < (n-1-k-3).choose (k-4) ∧
    3*(n-k).choose (k-1)+(n-k+7).choose 8 < (n-k+7).choose (k-1) := by
  have poly := (Nat.choose_le_pow (n-k+7) 8).trans (Nat.pow_le_pow_left (by omega : n-k+7 ≤ 5*k) 8)
  have scale := (Nat.mul_le_mul_left 20000 poly).trans_lt (eight_poly hk)
  have layer := choose_lower_shift (r := k-1) (b := n-1-k) (by omega) (by omega)
  have rank := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k-4 ≤ k-1-1)
  have big := scale.trans_le (rank.trans layer)
  have extra := (central_choose_lower (k-4)).trans (Nat.choose_le_choose (k-4) (by omega : 2*(k-4) ≤ n-1-k-3))
  have gap := choose_ratio_iter (c := 4) (z := 7) (a := n-k) (r := k-1) (by omega) (by omega) 7 (by decide)
  have left := big.trans_le (Nat.choose_le_choose (k-1) (by omega : n-1-k ≤ n-k))
  exact ⟨big,by omega,by omega⟩

theorem small_rank_core {n k : ℕ} (hk : 100 ≤ k) (lo : 3*k-2 ≤ n) (hi : n ≤ 5*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (big : c.family.card ≤ F.card) :
    ∃ x, (away F x).card < (n-k+7).choose 8 := by
  by_contra! h
  have cut := (small_rank_cut hk lo hi).2.2
  have d := diversity_aprime (s := 8) (by omega) lo (by omega) F sz inter
    (by rw [show n-k+8-1=n-k+7 by omega]; exact h)
  rw [show n-k+8-1=n-k+7 by omega] at d
  have ref := c.lower_bound_three_blocks (by omega)
  omega

end Tau4Covering
