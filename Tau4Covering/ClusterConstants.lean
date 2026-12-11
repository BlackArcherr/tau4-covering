module

public import Tau4Covering.ClusterTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform estimates for private witnesses and empty hearts in Appendix Б -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- The probability forms of ψ and ι in Б.3 and Б.8, with arbitrary rank r. -/
theorem witness_probabilities {b r : ℕ} (size : 3≤r) (room : r≤b) :
    let U : ℚ := b.choose r
    let θ : ℚ := (r:ℚ)/b
    let ψ : ℚ := ((b-2).choose (r-2):ℚ)/U
    let ι : ℚ := ((b-3).choose (r-3):ℚ)/U
    ψ=(r:ℚ)*(r-1)/((b:ℚ)*(b-1)) ∧ (1-1/(r:ℚ))*θ^2≤ψ ∧
    ι=(r:ℚ)*(r-1)*(r-2)/((b:ℚ)*(b-1)*(b-2)) ∧ θ^3*(1-6/((r:ℚ)-2))≤ι := by
  let U : ℚ := b.choose r; let W : ℚ := (b-1).choose (r-1)
  let E : ℚ := (b-2).choose (r-2); let I : ℚ := (b-3).choose (r-3)
  have R : (3:ℚ)≤r := by exact_mod_cast size
  have B : (3:ℚ)≤b := by exact_mod_cast size.trans room
  have U₀ : 0<U := by dsimp [U]; exact_mod_cast Nat.choose_pos room
  have b₀ : (0:ℚ)<b := by linarith
  have b₁ : (0:ℚ)<b-1 := by linarith
  have b₂ : (0:ℚ)<b-2 := by linarith
  have r₀ : (0:ℚ)<r := by linarith
  have r₂ : (0:ℚ)<r-2 := by linarith
  have step (i : ℕ) (cap : i<r) :
      ((b:ℚ)-i)*((b-(i+1)).choose (r-(i+1)):ℚ)=((b-i).choose (r-i):ℚ)*((r:ℚ)-i) := by
    have h := Nat.add_one_mul_choose_eq (b-(i+1)) (r-(i+1))
    rw [show b-(i+1)+1=b-i by omega,show r-(i+1)+1=r-i by omega] at h
    rw [← Nat.cast_sub (by omega : i≤b),← Nat.cast_sub (by omega : i≤r)]; exact_mod_cast h
  have s₁ := step 0 (by omega); have s₂ := step 1 (by omega); have s₃ := step 2 (by omega)
  simp only [Nat.cast_zero,sub_zero,Nat.zero_add,Nat.sub_zero] at s₁
  change (b:ℚ)*W=U*r at s₁
  change ((b:ℚ)-1)*E=W*(r-1) at s₂; change ((b:ℚ)-2)*I=E*(r-2) at s₃
  have e : E/U=(r:ℚ)*(r-1)/((b:ℚ)*(b-1)) := by
    apply (div_eq_div_iff U₀.ne' (mul_pos b₀ b₁).ne').mpr
    calc E*((b:ℚ)*(b-1)) = (b:ℚ)*((b-1)*E) := by ring
         _ = _ := by rw [s₂,← mul_assoc,s₁]; ring
  have j : I/U=(r:ℚ)*(r-1)*(r-2)/((b:ℚ)*(b-1)*(b-2)) := by
    apply (div_eq_div_iff U₀.ne' (mul_pos (mul_pos b₀ b₁) b₂).ne').mpr
    calc I*((b:ℚ)*(b-1)*(b-2)) = (b:ℚ)*((b-1)*((b-2)*I)) := by ring
         _ = _ := by rw [s₃,← mul_assoc ((b:ℚ)-1),s₂,← mul_assoc (b:ℚ),← mul_assoc (b:ℚ),s₁]; ring
  refine ⟨e,?_,j,?_⟩
  · rw [e]
    calc
      _ = (r:ℚ)*(r-1)/((b:ℚ)*b) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg r₀.le (by linarith)) (mul_pos b₀ b₁)
        (mul_le_mul_of_nonneg_left (by linarith) b₀.le)
  · rw [j]
    have nonneg : 0≤(r:ℚ)*(r-1)*(r-2) := mul_nonneg (mul_nonneg r₀.le (by linarith)) r₂.le
    have rat : (r:ℚ)^3*(1-6/((r:ℚ)-2)) ≤ (r:ℚ)*(r-1)*(r-2) := by
      apply le_of_mul_le_mul_right (a := (r:ℚ)-2) _ r₂
      rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ r₂.ne']
      nlinarith only [r₀, mul_nonneg (sq_nonneg (r:ℚ)) r₀.le, mul_nonneg (by linarith : 0≤(r:ℚ)-1) r₀.le]
    calc
      _ = ((r:ℚ)^3*(1-6/((r:ℚ)-2)))/((b:ℚ)^3) := by rw [div_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_right rat (pow_nonneg b₀.le 3)
      _ ≤ _ := div_le_div_of_nonneg_left nonneg (mul_pos (mul_pos b₀ b₁) b₂)
        (by rw [pow_succ,pow_two]; gcongr <;> linarith)

/-- A cluster with empty heart loses more than 4.99 layers, and its loss
exceeds the reference loss by more than 0.48 layers. -/
theorem empty_cluster_gap {n k : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k)
    (x : Fin n) (c : Config (Fin n) k) (S : Family (Fin n)) (link : Linked 250 S)
    (sz : (S : Set (Finset (Fin n))).Sized k) (outside : ∀ A ∈ S, x ∉ A)
    (empty : heart (univ.erase x) S=∅) :
    let U := (n-1-k).choose (k-1)
    let L := (misses (univ.erase x) (k-1) S).card
    let R := (misses (univ.erase c.center) (k-1) c.core).card
    499*U<100*L ∧ 100*R+48*U<100*L := by
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k; let r := k-1; let U := b.choose r; let Q := (b-250).choose r
  let L := (misses V r S).card; let W := (b-1).choose (r-1)
  have pos : 0<U := Nat.choose_pos (by dsimp [b,r]; omega)
  have h := link.heart_loss (r := r) (by dsimp [r]; omega)
    (fun A h => subset_erase.mpr ⟨subset_univ A,outside A h⟩) (fun A h => sz h)
  rw [empty,card_empty,Nat.sub_zero,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  change 250*U+k*(U-Q)≤250*L at h
  have m := Nat.mul_le_mul_right (U-Q) hk
  have dec := avoidance_decay_scaled (b := b) (r := r) (A := 10000) (B := 9092)
    (by dsimp [r]; omega) (by decide) (by dsimp [b,r]; omega) 250
  change 10000^250*Q ≤ 9092^250*U at dec
  have coeff : 10^10*(9092:ℕ)^250<10000^250 := by decide
  have zero : 10^10*Q<U := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10000^250)
    calc _ = 10^10*(10000^250*Q) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ dec
         _ = (10^10*9092^250)*U := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right coeff pos
  have up := c.misses_upper (by omega)
  change _ ≤ 3*(U+W) at up
  have w := (linear_cluster_numbers hk lo hi).2.2.1
  change 1000*(2*W) ≤ 1001*U at w
  change 499*U<100*L ∧ 100*_+48*U<100*L
  constructor <;> omega

end Tau4Covering
