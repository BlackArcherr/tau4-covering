module

public import Tau4Covering.SharpLinearMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The row-by-row numerical margins in the table of Lemma Б.12 -/

@[expose] public section

namespace Tau4Covering
open Finset

private theorem far_pair_polynomial {x : ℚ} (lo : 9/100≤x) (hi : x≤501/1000) :
    201/1000 < 2-3*x-2*(1-x)^3 := by
  let a : ℚ := 9/100; let b : ℚ := 501/1000
  have l : 0≤x-a := sub_nonneg.mpr lo
  have h : 0≤b-x := sub_nonneg.mpr hi
  have conc := mul_nonneg (mul_nonneg l h) (show 0≤6-2*(x+a+b) by dsimp [a,b]; linarith)
  have f₁ := mul_nonneg h (show 0≤(2-3*a-2*(1-a)^3)-(21/100) by norm_num [a])
  have f₂ := mul_nonneg l (show 0≤(2-3*b-2*(1-b)^3)-(21/100) by norm_num [b])
  dsimp [a,b] at conc f₁ f₂
  nlinarith only [conc,f₁,f₂]

/-- The seven numbers compare the minimum summed losses of cases а–ж with
the common upper bound for the reference loss, allowing the full cross error.
The extra term 4 in each row is four millionths of U. -/
theorem critical_table_numbers {k n : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k) :
    let b := n-1-k
    let r := k-1
    let U := b.choose r
    let W := (b-1).choose (r-1)
    let E := (b-2).choose (r-2)
    let I := (b-3).choose (r-3)
    let Q := (b-3).choose r
    let B := 3*(U+W)
    1000000*B+490004*U < 1000000*(5*U) ∧
    1000000*B+490004*U < 1000000*(4*U+2*W) ∧
    1000000*B+240004*U < 1000000*(4*U+W+E) ∧
    1000000*B+8004*U < 1000000*(B+E) ∧
    1000000*B+200004*U+2000000*Q < 1000000*(5*U) ∧
    1000000*B+744*U < 1000000*(B+I) ∧
    1000000*B+8004*U < 1000000*(B+E) := by
  let b := n-1-k; let r := k-1
  let U := b.choose r; let W := (b-1).choose (r-1)
  let E := (b-2).choose (r-2); let Q := (b-3).choose r
  let θ : ℚ := (r:ℚ)/b
  have bp : (0:ℚ)<b := by exact_mod_cast (show 0<b by dsimp [b]; omega)
  have rp : (999:ℚ)≤r := by exact_mod_cast (show 999≤r by dsimp [r]; omega)
  have le : r≤b := by dsimp [b,r]; omega
  have u : (0:ℚ)<U := by exact_mod_cast Nat.choose_pos le
  have l : 9/100≤θ := by
    apply (le_div_iff₀ bp).mpr
    have hh : (9:ℚ)*b ≤ 100*r := by exact_mod_cast (show 9*b≤100*r by dsimp [r,b]; omega)
    linarith
  have h : θ≤501/1000 := by
    apply (div_le_iff₀ bp).mpr
    have hh : (1000:ℚ)*r ≤ 501*b := by exact_mod_cast (show 1000*r≤501*b by dsimp [r,b]; omega)
    linarith
  have s₁ := Nat.add_one_mul_choose_eq (b-1) (r-1)
  have s₂ := Nat.add_one_mul_choose_eq (b-2) (r-2)
  rw [show b-1+1=b by omega,show r-1+1=r by omega] at s₁
  rw [show b-2+1=b-1 by omega,show r-2+1=r-1 by omega] at s₂
  have e₁ : (b:ℚ)*W=U*r := by exact_mod_cast s₁
  have e₂ : ((b:ℚ)-1)*E=W*((r:ℚ)-1) := by
    have H : ((b-1:ℕ):ℚ)*E=W*((r-1:ℕ):ℚ) := by exact_mod_cast s₂
    simpa [Nat.cast_sub (show 1≤b by omega),Nat.cast_sub (show 1≤r by omega)] using H
  have w : (W:ℚ)=θ*U := by
    dsimp [θ]; field_simp [bp.ne']; linarith
  have be : (1:ℚ)<b := by exact_mod_cast (show 1<b by dsimp [b]; omega)
  have delta : 998/999*θ ≤ ((r:ℚ)-1)/((b:ℚ)-1) := by
    apply (le_div_iff₀ (sub_pos.mpr be)).mpr
    have q : θ*(b:ℚ)=r := div_mul_cancel₀ _ bp.ne'
    have r₀ : 0≤θ := by linarith
    linarith
  have e : (998/999)*θ^2*U ≤ (E:ℚ) := by
    have m := mul_le_mul_of_nonneg_right delta (Nat.cast_nonneg W : (0:ℚ)≤W)
    have id : (((r:ℚ)-1)/((b:ℚ)-1))*W=E := by
      field_simp [show (b:ℚ)-1≠0 by linarith]; linarith
    rw [id,w] at m; linarith
  have qStep := avoidance_decay_scaled (b := b) (r := r) (A := b) (B := b-r) (by omega)
    (Nat.sub_le b r) (by rw [Nat.sub_sub_self le,Nat.mul_comm]) 3
  have qB : (b:ℚ)^3*Q ≤ ((b:ℚ)-r)^3*U := by
    have H : (b:ℚ)^3*Q ≤ ((b-r:ℕ):ℚ)^3*U := by exact_mod_cast qStep
    simpa [Nat.cast_sub le] using H
  have q : (Q:ℚ)≤(1-θ)^3*U := by
    apply le_of_mul_le_mul_left (a := (b:ℚ)^3) _ (pow_pos bp _)
    apply qB.trans_eq
    dsimp [θ]; field_simp
  have eLow : (808/100000:ℚ)<998/999*θ^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤9/100) l 2
    linarith
  have cMin : (241/1000:ℚ)<1-2*θ+998/999*θ^2 := by
    have q₂ := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤499/1000) (by linarith : 499/1000≤1-θ) 2
    have θ₂ := pow_le_pow_left₀ (by linarith : 0≤θ) h 2
    nlinarith only [q₂,θ₂]
  have far := mul_lt_mul_of_pos_right (far_pair_polynomial l h) u
  have middle := mul_lt_mul_of_pos_right cMin u
  have small : (8004/1000000:ℚ)*U < (E:ℚ) :=
    (mul_lt_mul_of_pos_right (by linarith only [eLow] : (8004/1000000:ℚ)<998/999*θ^2) u).trans_le (by simpa [mul_assoc] using e)
  have θu := mul_le_mul_of_nonneg_right h u.le
  let B := 3*(U+W)
  have im := iota_linear hk lo hi
  change 744*U<1000000*(b-3).choose (r-3) at im
  let I := (b-3).choose (r-3)
  change 1000000*B+490004*U < 1000000*(5*U) ∧
    1000000*B+490004*U < 1000000*(4*U+2*W) ∧
    1000000*B+240004*U < 1000000*(4*U+W+E) ∧
    1000000*B+8004*U < 1000000*(B+E) ∧
    1000000*B+200004*U+2000000*Q < 1000000*(5*U) ∧
    1000000*B+744*U < 1000000*(B+I) ∧ 1000000*B+8004*U < 1000000*(B+E)
  change 744*U<1000000*I at im
  refine ⟨?_,?_,?_,?_,?_,by omega,?_⟩ <;>
    (dsimp only [B]; apply (Nat.cast_lt (α := ℚ)).mp; push_cast; rw [w]; linarith only [θu,far,middle,small,e,q,u])

end Tau4Covering
