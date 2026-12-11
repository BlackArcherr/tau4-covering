module

public import Tau4Covering.LocalLoss
import Mathlib.Tactic.Ring

/-! # Exact prices for small clusters and the numerical gap -/

@[expose] public section

namespace Tau4Covering

private theorem next_choose {b r : ℕ} (h : 2*r+1 ≤ b) :
    b.choose r ≤ b.choose (r+1) := by
  have hh := Nat.choose_succ_right_eq b r
  apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
  rw [hh]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Moving two ranks towards the symmetric rank cannot decrease the count. -/
private theorem two_ranks {b r : ℕ} (h : 2*r+2 ≤ b) :
    b.choose r ≤ b.choose (r+2) := by
  by_cases hh : 2*r+2 = b
  · exact (Nat.choose_symm_of_eq_add (n := b) (a := r) (b := r+2) (by omega)).le
  · exact (next_choose (r := r) (b := b) (by omega)).trans (next_choose (by omega))

private theorem grow_twelve {b r : ℕ} (hr : 0 < r) (hb : r ≤ b) (h : b ≤ 12*r) :
    b.choose r ≤ 12*(b-1).choose (r-1) := by
  have eq := Nat.add_one_mul_choose_eq (b-1) (r-1)
  rw [show b-1+1 = b by omega,show r-1+1 = r by omega] at eq
  apply Nat.le_of_mul_le_mul_right (c := r) _ hr
  rw [← eq,show 12*(b-1).choose (r-1)*r = (12*r)*(b-1).choose (r-1) by ac_rfl]
  exact Nat.mul_le_mul_right _ h

theorem local_cluster_order {b r : ℕ} (hr : 3 ≤ r) (room : 2*r-1 ≤ b) :
    (b-2).choose (r-2) ≤ (b-2).choose (r-1) ∧
    (b-3).choose (r-3) ≤ (b-3).choose (r-2) ∧ (b-3).choose (r-3) ≤ (b-3).choose (r-1) := by
  have a := next_choose (r := r-2) (b := b-2) (by omega)
  have b' := next_choose (r := r-3) (b := b-3) (by omega)
  have c := two_ranks (r := r-3) (b := b-3) (by omega)
  rw [show r-2+1=r-1 by omega] at a
  rw [show r-3+1=r-2 by omega] at b'
  rw [show r-3+2=r-1 by omega] at c
  exact ⟨a,b',c⟩

/-- Raw binomial counts used in B.7–12. W is the contribution of the
second adjacent edge. The contribution of three prescribed points alone
exceeds the required gap, even after the cross-cluster error. -/
theorem linear_cluster_numbers {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k) :
    let b := n-1-k
    let r := k-1
    let U := b.choose r
    let W := (b-1).choose (r-1)
    let E₂ := (b-2).choose (r-2)
    let E₃ := (b-3).choose (r-3)
    0 < U ∧ 100*(2*W) ≤ 101*U ∧ 1000*(2*W) ≤ 1001*U ∧
    U ≤ 144*E₂ ∧ U ≤ 1728*E₃ ∧
    E₂ ≤ (b-2).choose (r-1) ∧ E₃ ≤ (b-3).choose (r-2) ∧ E₃ ≤ (b-3).choose (r-1) := by
  dsimp only
  let b := n-1-k
  let r := k-1
  have hr : 999 ≤ r := by dsimp [r]; omega
  have hb : 2*r-1 ≤ b := by dsimp [b,r]; omega
  have hm : b ≤ 11*r+10 := by dsimp [b,r]; omega
  have ec := Nat.add_one_mul_choose_eq (b-1) (r-1)
  rw [show b-1+1 = b by omega,show r-1+1 = r by omega] at ec
  have ratio : 1000*(2*(b-1).choose (r-1)) ≤ 1001*b.choose r := by
    apply Nat.le_of_mul_le_mul_right (c := b) _ (by omega)
    calc
      _ = 2000*(b*(b-1).choose (r-1)) := by ring
      _ = b.choose r * (2000*r) := by rw [ec]; ac_rfl
      _ ≤ b.choose r * (1001*b) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have h₁ := grow_twelve (r := r) (b := b) (by omega) (by omega) (by omega)
  have h₂ := grow_twelve (r := r-1) (b := b-1) (by omega) (by omega) (by omega)
  have h₃ := grow_twelve (r := r-2) (b := b-2) (by omega) (by omega) (by omega)
  rw [show b-1-1=b-2 by omega,show r-1-1=r-2 by omega] at h₂
  rw [show b-2-1=b-3 by omega,show r-2-1=r-3 by omega] at h₃
  have a := next_choose (r := r-2) (b := b-2) (by omega)
  have b' := next_choose (r := r-3) (b := b-3) (by omega)
  have c := two_ranks (r := r-3) (b := b-3) (by omega)
  rw [show r-2+1=r-1 by omega] at a
  rw [show r-3+1=r-2 by omega] at b'
  rw [show r-3+2=r-1 by omega] at c
  change 0 < b.choose r ∧ _
  refine ⟨Nat.choose_pos (by omega),?_,ratio,?_,?_,a,b',c⟩
  · change 100*(2*(b-1).choose (r-1)) ≤ 101*b.choose r; omega
  · change b.choose r ≤ 144*(b-2).choose (r-2); omega
  · change b.choose r ≤ 1728*(b-3).choose (r-3); omega

end Tau4Covering
