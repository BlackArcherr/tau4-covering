module

public import Tau4Covering.MediumCore
import Mathlib.Tactic.Ring

/-! # The uniform deficit of 0.0014 of a star (Appendix A(a)) -/

@[expose] public section

namespace Tau4Covering

private theorem adjacent_double {a r : ℕ} (h : 2*(r+1) ≤ a-r) : 2*a.choose r ≤ a.choose (r+1) := by
  apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
  rw [Nat.choose_succ_right_eq,show 2*a.choose r*(r+1)=a.choose r*(2*(r+1)) by ring]
  exact Nat.mul_le_mul_left _ h

private theorem three_layer_ratio {n k : ℕ} (hk : 4 ≤ k) :
    (n-1).choose (k-1)*(k-3)^3 ≤ (n-1).choose (k-4)*n^3 := by
  let N := n-1
  have step (i : ℕ) (h : k-3 ≤ i+1) : N.choose (i+1)*(k-3) ≤ N.choose i*n :=
    (Nat.mul_le_mul_left _ h).trans ((Nat.choose_succ_right_eq ..).le.trans (Nat.mul_le_mul_left _ (by dsimp [N]; omega)))
  have a := step (k-2) (by omega)
  have b := step (k-3) (by omega)
  have c := step (k-4) (by omega)
  rw [show k-2+1=k-1 by omega] at a
  rw [show k-3+1=k-2 by omega] at b
  rw [show k-4+1=k-3 by omega] at c
  calc _ = (N.choose (k-1)*(k-3))*((k-3)^2) := by dsimp [N]; ring
       _ ≤ _ := Nat.mul_le_mul_right _ a
       _ = (N.choose (k-2)*(k-3))*(n*(k-3)) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ b
       _ = (N.choose (k-3)*(k-3))*n^2 := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ c
       _ = _ := by dsimp [N]; ring

/-- Throughout the quadratic interval the construction contains more than
one seventieth of a full star. -/
private theorem quadratic_reference {n k : ℕ} (c : Config (Fin n) k) (hk : 1000 ≤ k)
    (lo : k^2 ≤ 2*n) (hi : n ≤ 2*k^2) : (n-1).choose (k-1) ≤ 70*c.family.card := by
  let m := (n-1)/(2*k+4)
  have low : 500*k ≤ n := by have := Nat.mul_le_mul_right k hk; rw [Nat.pow_two] at lo; omega
  have small : m*(2*k+4) ≤ n-1 := Nat.div_mul_le_self ..
  have next : n-1 < (m+1)*(2*k+4) := by
    by_contra! h
    have := (Nat.le_div_iff_mul_le (by omega : 0<2*k+4)).mpr h
    change m+1 ≤ m at this; omega
  have hm : 240 ≤ m := (Nat.le_div_iff_mul_le (by omega : 0<2*k+4)).mpr (by omega)
  have full : m ≤ k-1 := by
    by_contra! h
    have comp := (Nat.mul_le_mul_right (2*k+4) (by omega : k ≤ m)).trans small
    rw [show k*(2*k+4)=2*k^2+4*k by ring] at comp; omega
  have boxroom : 3*m+(k-4) ≤ n-1 := by
    have mlow := Nat.mul_le_mul_left m (by omega : 2 ≤ 2*k)
    rw [Nat.mul_add] at small; omega
  have keep := choose_keep_blocks (a := n-1) (h := m) (r := k-4) 3 (by omega) boxroom
    (by have grew := Nat.mul_le_mul_left (2*m) (Nat.sub_le k 4)
        rw [show m*(2*k+4)=2*m*k+4*m by ring] at small; omega)
  have compare : 20*n ≤ 41*(m*(k-3)) := by
    have bound : 20*((m+1)*(2*k+4)) ≤ 41*(m*(k-3)) := by
      obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hm
      obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le hk
      rw [ei,ej,show 1000+j-3=997+j by omega]; ring_nf; omega
    exact (Nat.mul_le_mul_left 20 (by omega : n ≤ (m+1)*(2*k+4))).trans bound
  have power := Nat.pow_le_pow_left compare 3
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at power
  let B := (n-1).choose (k-4)
  let C := (n-1-3*m).choose (k-4)
  let K := (k-3)^3
  change B ≤ 8*C at keep
  have layers := three_layer_ratio (n := n) (by omega : 4 ≤ k)
  change (n-1).choose (k-1)*K ≤ B*n^3 at layers
  change 8000*n^3 ≤ 68921*(m^3*K) at power
  have price := c.subblocks_lower (by omega) m full
  change m^3*C ≤ c.family.card at price
  apply Nat.le_of_mul_le_mul_right (c := 8000*K) _ (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
  calc _ = 8000*((n-1).choose (k-1)*K) := by ring
       _ ≤ 8000*(B*n^3) := Nat.mul_le_mul_left _ layers
       _ = B*(8000*n^3) := by ring
       _ ≤ (8*C)*(68921*(m^3*K)) := Nat.mul_le_mul keep power
       _ = 551368*((m^3*C)*K) := by ring
       _ ≤ (70*8000)*(c.family.card*K) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ price)
       _ = _ := by ring

/-- Theorem A(a) with the signed deficit written as an integer inequality. -/
theorem quadratic_diversity_fraction {n k : ℕ} (hk : 1000 ≤ k) (lo : k^2 ≤ 2*n) (hi : n ≤ 2*k^2)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting)
    (diversity : ∀ x, (n-6).choose (k-5) ≤ (away F x).card) :
    5000*F.card+7*(n-1).choose (k-1) < 5000*c.family.card := by
  have nlow : 500*k ≤ n := by have := Nat.mul_le_mul_right k hk; rw [Nat.pow_two] at lo; omega
  have rep := quadratic_reference c hk lo hi
  let H := (n-1).choose (k-2)
  let S := (n-1).choose (k-1)
  have scale : 498*H ≤ S := by
    have h := Nat.choose_succ_right_eq (n-1) (k-2)
    rw [show k-2+1=k-1 by omega] at h
    apply Nat.le_of_mul_le_mul_right (c := k-1) _ (by omega)
    rw [show 498*H*(k-1)=H*(498*(k-1)) by ring]
    change _ ≤ (n-1).choose (k-1)*(k-1); rw [h]
    exact Nat.mul_le_mul_left _ (by omega)
  have sym : (n-6).choose (n-1-k)=(n-6).choose (k-5) := Nat.choose_symm_of_eq_add (by omega)
  have dich := diversity_dichotomy (a := n-6) (by omega) (by omega) (by omega) (by omega) F sz inter
    (fun x => sym ▸ diversity x)
  have bound : F.card ≤ 6*H := by
    rcases dich with h|h
    · rw [sym] at h
      have drop := choose_drop (n-1) 5 (k-1) (by omega) (by omega)
      rw [show n-1-5=n-6 by omega,show k-1-1=k-2 by omega] at drop
      have mono := Nat.choose_le_choose (k-2) (Nat.sub_le (n-1) 1)
      have a := adjacent_double (a := n-6) (r := k-5) (by omega)
      have b := adjacent_double (a := n-6) (r := k-4) (by omega)
      have d := adjacent_double (a := n-6) (r := k-3) (by omega)
      rw [show k-5+1=k-4 by omega] at a
      rw [show k-4+1=k-3 by omega] at b
      rw [show k-3+1=k-2 by omega] at d
      have c₀ := Nat.choose_le_choose (k-2) (show n-6 ≤ n-1 by omega)
      dsimp [H]; omega
    · dsimp [H]; omega
  have sp : 0 < S := Nat.choose_pos (by omega)
  change S ≤ 70*c.family.card at rep
  change 5000*F.card+7*S < 5000*c.family.card; omega

end Tau4Covering
