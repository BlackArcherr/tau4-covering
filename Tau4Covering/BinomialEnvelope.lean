module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A two-sided geometric envelope for a binomial coefficient (Lemma 7.1) -/

@[expose] public section

namespace Tau4Covering

/-- Ratio of consecutive binomial coefficients at v. -/
def binRatio (v t : ℕ) : ℚ := ((v:ℚ)-t)/v

/-- Scale a coefficient back to v along its geometric tangent. -/
def binScaled (v t w : ℕ) : ℚ := (w.choose t : ℚ)*(binRatio v t)^((w:ℤ)-v)

private theorem ratio_pos {v t : ℕ} (ht : 0<t) (hv : t<v) : 0<binRatio v t := by
  unfold binRatio; exact div_pos (sub_pos.mpr (by exact_mod_cast hv)) (by exact_mod_cast (show 0<v by omega))

private theorem ratio_id {v t : ℕ} (hv : 0<v) : (v:ℚ)*binRatio v t=v-t := by
  unfold binRatio
  have h : (v:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hv
  field_simp

private theorem scaled_nonneg {v t : ℕ} (ht : 0<t) (hv : t<v) (w : ℕ) : 0 ≤ binScaled v t w :=
  mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (ratio_pos ht hv).le _)

private theorem scaled_step {v t : ℕ} (ht : 0<t) (hv : t<v) (w : ℕ) (hw : t ≤ w+1) :
    ((w:ℚ)+1-t)*binScaled v t (w+1) = ((w:ℚ)+1)*binRatio v t*binScaled v t w := by
  have coeff : ((w+1).choose t : ℚ)*((w:ℚ)+1-t) = (w.choose t : ℚ)*((w:ℚ)+1) := by
    exact_mod_cast (Nat.choose_mul_succ_eq w t).symm
  unfold binScaled
  rw [show ((w+1:ℕ):ℤ)-v=((w:ℤ)-v)+1 by omega,zpow_add_one₀ (ratio_pos ht hv).ne']
  linear_combination ((binRatio v t)^((w:ℤ)-v)*binRatio v t)*coeff

private theorem slope {v t : ℕ} (ht : 0<t) (hv : t<v) (w : ℕ) :
    (v:ℚ)*(((w:ℚ)+1)*binRatio v t-((w:ℚ)+1-t)) = (t:ℚ)*((v:ℚ)-(w+1)) := by
  linear_combination ((w:ℚ)+1)*ratio_id (v := v) (t := t) (by omega)

theorem bin_scaled_upper {v t : ℕ} (ht : 0<t) (hv : t<v) (w : ℕ) :
    binScaled v t w ≤ (v.choose t : ℚ) := by
  have vpos : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have fbase : binScaled v t v=(v.choose t : ℚ) := by simp [binScaled]
  by_cases small : w<t
  · rw [binScaled,Nat.choose_eq_zero_of_lt small,Nat.cast_zero,zero_mul]; positivity
  by_cases low : w≤v
  · have monot (a : ℕ) (ha : t≤a) (aV : a<v) : binScaled v t a ≤ binScaled v t (a+1) := by
      have prod := slope ht hv a
      have h : 0 ≤ (v:ℚ)-(a+1) := sub_nonneg.mpr (by exact_mod_cast (show a+1≤v by omega))
      have pos := mul_nonneg (Nat.cast_nonneg (α := ℚ) t) h
      have b : ((a:ℚ)+1-t) ≤ ((a:ℚ)+1)*binRatio v t := by
        apply sub_nonneg.mp
        apply nonneg_of_mul_nonneg_right _ vpos
        rwa [prod]
      have c := mul_le_mul_of_nonneg_right b (scaled_nonneg ht hv a)
      rw [← scaled_step ht hv a (by omega)] at c
      exact le_of_mul_le_mul_left c (by have z : (t:ℚ) ≤ a := by exact_mod_cast ha
                                        linarith)
    have h (b : ℕ) (wb : w≤b) (bv : b≤v) : binScaled v t w ≤ binScaled v t b := by
      induction b, wb using Nat.le_induction with
      | base => exact le_rfl
      | succ b wb ih => exact (ih (by omega)).trans (monot b (by omega) (by omega))
    exact (h v low le_rfl).trans_eq fbase
  · have monot (a : ℕ) (hV : v≤a) : binScaled v t (a+1) ≤ binScaled v t a := by
      have prod := slope ht hv a
      have neg : (t:ℚ)*((v:ℚ)-(a+1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (sub_nonpos.mpr (by exact_mod_cast (show v≤a+1 by omega)))
      have b : ((a:ℚ)+1)*binRatio v t ≤ ((a:ℚ)+1-t) := by
        apply sub_nonpos.mp
        apply nonpos_of_mul_nonpos_right _ vpos
        rwa [prod]
      have c := mul_le_mul_of_nonneg_right b (scaled_nonneg ht hv a)
      rw [← scaled_step ht hv a (by omega)] at c
      exact le_of_mul_le_mul_left c (by have z : (t:ℚ)<a := by exact_mod_cast (show t<a by omega)
                                        linarith)
    have wV : v≤w := by omega
    clear small low
    induction w, wV using Nat.le_induction with
    | base => exact fbase.le
    | succ w h ih => exact (monot w h).trans ih

/-- For w within h below v (and without an upper restriction above v),
the loss from the geometric tangent is at most quadratic in v−w.
The denominator has been cleared. -/
theorem bin_scaled_lower {v t h : ℕ} (ht : 0<t) (hv : t+h<v) (w : ℕ) (hw : v ≤ w+h) :
    2*((v:ℚ)-h)*((v:ℚ)-t)*((v.choose t:ℚ)-binScaled v t w) ≤
      t*((v:ℚ)-w)*((v:ℚ)-w-1)*(v.choose t:ℚ) := by
  let R := binRatio v t
  let C : ℚ := v.choose t
  let X := binScaled v t
  let D : ℚ := ((v:ℚ)-h)*((v:ℚ)-t)
  have tv : t<v := by omega
  have vpos : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have cpos : 0≤C := Nat.cast_nonneg _
  have tpos : (0:ℚ)≤t := Nat.cast_nonneg _
  have diffpos : (0:ℚ)<v-t := sub_pos.mpr (by exact_mod_cast tv)
  have id := ratio_id (v := v) (t := t) (by omega)
  change (v:ℚ)*R=v-t at id
  have base : X v=C := by simp [X,binScaled,C]
  have upp (j : ℕ) : X j≤C := bin_scaled_upper ht tv j
  have below (j : ℕ) (jv : j<v) (low : v ≤ j+1+h) : D*(X (j+1)-X j) ≤ t*((v:ℚ)-(j+1))*C := by
    have jrt : t≤j+1 := by omega
    have step := scaled_step ht tv j jrt
    change ((j:ℚ)+1-t)*X (j+1) = ((j:ℚ)+1)*R*X j at step
    have m : (v:ℚ)*(((j:ℚ)+1)*R)*(X (j+1)-X j) = t*((v:ℚ)-(j+1))*X (j+1) := by
      linear_combination X (j+1) * (slope ht tv j) + (v:ℚ)*step
    have den : D ≤ (v:ℚ)*(((j:ℚ)+1)*R) := by
      have l : (v:ℚ)-h ≤ j+1 := by
        have sum : (v:ℚ) ≤ j+1+h := by exact_mod_cast low
        linarith
      have h := mul_le_mul_of_nonneg_right l diffpos.le
      dsimp [D]; calc _ ≤ _ := h
                      _ = _ := by linear_combination -((j:ℚ)+1)*id
    have n : 0 ≤ (v:ℚ)-(j+1) := sub_nonneg.mpr (by exact_mod_cast (show j+1 ≤ v by omega))
    rcases le_total (X j) (X (j+1)) with grow|drop
    · exact (mul_le_mul_of_nonneg_right den (sub_nonneg.mpr grow)).trans
        (m.le.trans (mul_le_mul_of_nonneg_left (upp _) (mul_nonneg tpos n)))
    · have hpos : 0≤D := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show h≤v by omega))) diffpos.le
      exact (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr drop)).trans (mul_nonneg (mul_nonneg tpos n) cpos)
  have above (j : ℕ) (jv : v ≤ j) : D*(X j-X (j+1)) ≤ t*((j:ℚ)+1-v)*C := by
    have step := scaled_step ht tv j (by omega)
    change ((j:ℚ)+1-t)*X (j+1) = ((j:ℚ)+1)*R*X j at step
    have m : (v:ℚ)*((j:ℚ)+1-t)*(X j-X (j+1)) = t*((j:ℚ)+1-v)*X j := by
      linear_combination -(X j)*(slope ht tv j) - (v:ℚ)*step
    have den : D ≤ (v:ℚ)*((j:ℚ)+1-t) := by
      dsimp [D]
      have directed : (v:ℚ)≤j := by exact_mod_cast jv
      exact mul_le_mul (by have := Nat.cast_nonneg (α := ℚ) h; linarith) (by linarith) diffpos.le vpos.le
    have n : 0 ≤ (j:ℚ)+1-v := sub_nonneg.mpr (by exact_mod_cast (show v≤j+1 by omega))
    rcases le_total (X (j+1)) (X j) with grow|drop
    · exact (mul_le_mul_of_nonneg_right den (sub_nonneg.mpr grow)).trans
        (m.le.trans (mul_le_mul_of_nonneg_left (upp _) (mul_nonneg tpos n)))
    · have hpos : 0≤D := mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show h≤v by omega))) diffpos.le
      exact (mul_nonpos_of_nonneg_of_nonpos hpos (sub_nonpos.mpr drop)).trans (mul_nonneg (mul_nonneg tpos n) cpos)
  change 2*((v:ℚ)-h)*((v:ℚ)-t)*(C-X w) ≤ t*((v:ℚ)-w)*((v:ℚ)-w-1)*C
  rw [show 2*((v:ℚ)-h)*((v:ℚ)-t)=2*D by dsimp [D]; ring]
  by_cases side : w≤v
  · have ray (m : ℕ) (mh : m≤h) : 2*D*(C-X (v-m)) ≤ t*(m:ℚ)*(m-1)*C := by
      induction m with
      | zero => simp [base]
      | succ m ih =>
        have prev := ih (by omega)
        have loc := below (v-(m+1)) (by omega) (by omega)
        have str : v-(m+1)+1=v-m := by omega
        rw [str] at loc
        have cast : ((v-(m+1):ℕ):ℚ)=v-(m+1) := by rw [Nat.cast_sub (by omega),Nat.cast_add_one]
        rw [cast] at loc
        push_cast
        linarith
    have q := ray (v-w) (by omega)
    rw [Nat.sub_sub_self side,Nat.cast_sub side] at q
    exact q
  · have ray (m : ℕ) : 2*D*(C-X (v+m)) ≤ t*(m:ℚ)*(m+1)*C := by
      induction m with
      | zero => simp [base]
      | succ m ih =>
        have loc := above (v+m) (by omega)
        rw [show v+(m+1)=v+m+1 by omega]
        push_cast at loc ⊢
        linarith
    have side' : v≤w := by omega
    have q := ray (w-v)
    rw [Nat.add_sub_of_le side',Nat.cast_sub side'] at q
    linarith

end Tau4Covering
