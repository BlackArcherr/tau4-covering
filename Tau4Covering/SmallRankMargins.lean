module

public import Tau4Covering.SmallRankTable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Turning interval certificates into exact binomial inequalities -/

@[expose] public section

namespace Tau4Covering

structure LinearMargins (k b r g M D : ℕ) : Prop where
  cutoff : 3*(b.choose r+(b-1).choose (r-1))+g ≤ M*(b-2).choose (r-2)
  heart : D*(3*(b.choose r+(b-1).choose (r-1))+g) ≤
    D*b.choose r+k*(b.choose r-(b-D).choose r)
  cross : g+(M-1).choose 2*(b-(D+1)).choose r ≤ (b-3).choose (r-3)
  ranks : (b-3).choose (r-3) ≤ (b-2).choose (r-2)
  fiveClusters : 3*(b-1).choose (r-1)+(b-3).choose (r-3) ≤ 2*b.choose r
  twoPairs : (b-1).choose (r-1)+(b-3).choose (r-3) ≤ b.choose r
  threeEdges : 2*(b-1).choose (r-1)+(b-3).choose (r-3) ≤ b.choose r+(b-2).choose (r-2)

private theorem norm_avoid {b r : ℕ} (hr : 0<r) (rb : r≤b) (j : ℕ) :
    ((b-j).choose r : ℚ) ≤ (1-(r:ℚ)/b)^j*(b.choose r : ℚ) := by
  have h := avoidance_decay_scaled (b := b) (r := r) (A := b) (B := b-r) hr (Nat.sub_le ..)
    (by rw [Nat.sub_sub_self rb,Nat.mul_comm]) j
  have real : (b:ℚ)^j*((b-j).choose r : ℚ) ≤ ((b:ℚ)-r)^j*(b.choose r : ℚ) := by exact_mod_cast h
  have pos : 0<(b:ℚ) := by exact_mod_cast (show 0<b by omega)
  apply le_of_mul_le_mul_left (a := (b:ℚ)^j) _ (pow_pos pos _)
  have e : 1-(r:ℚ)/b=((b:ℚ)-r)/b := by field_simp
  rw [e,div_pow]; field_simp at *; exact real

private theorem adjacent_fraction {b r : ℕ} (j : ℕ) (hj : j<r) (rb : r≤b) :
    (((b-j-1).choose (r-j-1) : ℕ):ℚ) = ((r:ℚ)-j)/((b:ℚ)-j)*((b-j).choose (r-j) : ℚ) := by
  have h := Nat.add_one_mul_choose_eq (b-j-1) (r-j-1)
  rw [show b-j-1+1=b-j by omega,show r-j-1+1=r-j by omega] at h
  have den : (0:ℚ)<b-j := sub_pos.mpr (by exact_mod_cast (show j<b by omega))
  apply mul_left_cancel₀ den.ne'
  calc _ = ((b-j).choose (r-j) : ℚ)*((r:ℚ)-j) := by
         rw [← Nat.cast_sub (show j≤b by omega),← Nat.cast_sub hj.le]; exact_mod_cast h
       _ = ((b:ℚ)-j)*(((r:ℚ)-j)/((b:ℚ)-j)*((b-j).choose (r-j) : ℚ)) := by field_simp

set_option maxHeartbeats 1500000 in
theorem small_rank_margins {n k g : ℕ} (hk : 100 ≤ k) (lo : 3*k-2 ≤ n) (hi : 10*n ≤ 47*k)
    (small : 20000*g ≤ (n-1-k).choose (k-1)) :
    ∃ M D, 0<M ∧ 0<D ∧ LinearMargins k (n-1-k) (k-1) g M D := by
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let E₂ := (b-2).choose (r-2)
  let E₃ := (b-3).choose (r-3)
  let θ : ℚ := (r:ℚ)/b
  let p : ℚ := ((r:ℚ)-1)/(b-1)
  let z : ℚ := ((r:ℚ)-2)/(b-2)
  have r₀ : 99 ≤ r := by dsimp [r]; omega
  have rb : r ≤ b := by dsimp [r,b]; omega
  have r₁ : (99:ℚ) ≤ r := by exact_mod_cast r₀
  have R : (r:ℚ) ≤ b := by exact_mod_cast rb
  have bpos : (0:ℚ)<b := by linarith
  have b₁ : (0:ℚ)<b-1 := by linarith
  have b₂ : (0:ℚ)<b-2 := by linarith
  have tpos : (0:ℚ)≤θ := div_nonneg (Nat.cast_nonneg _) bpos.le
  have u₀ : 0 < U := Nat.choose_pos rb
  have u : (0:ℚ)<U := by exact_mod_cast u₀
  have lower : (67:ℚ)/250 ≤ θ := by
    apply (le_div_iff₀ bpos).mpr
    have h : 67*b ≤ 250*r := by dsimp [b,r]; omega
    have h' : (67:ℚ)*b ≤ 250*r := by exact_mod_cast h
    linarith
  have upper : θ < 126/250 := by
    apply (div_lt_iff₀ bpos).mpr
    have h : 250*r < 126*b := by dsimp [b,r]; omega
    have h' : (250:ℚ)*r < 126*b := by exact_mod_cast h
    linarith
  obtain ⟨M,D,mpos,dpos,cut,heart,cross⟩ := linear_cut_table θ lower upper
  have probability (j : ℚ) (hj : 0≤j) (jb : j < b) : ((r:ℚ)-j)/(b-j) ≤ θ := by
    change _ ≤ (r:ℚ)/b
    apply (div_le_div_iff₀ (by linarith) bpos).mpr
    nlinarith [mul_nonneg hj (sub_nonneg.mpr R)]
  have pHigh : p ≤ θ := probability 1 (by decide) (by linarith)
  have zHigh : z ≤ θ := probability 2 (by decide) (by linarith)
  have p₀ : 0≤p := div_nonneg (by linarith) b₁.le
  have z₀ : 0≤z := div_nonneg (by linarith) b₂.le
  have lowFactor (j c : ℚ) (cpos : 0≤c) (jb : j<b) (j₀ : 0≤j) (h : c*r ≤ (r:ℚ)-j) :
      c*θ ≤ ((r:ℚ)-j)/(b-j) := by
    change c*((r:ℚ)/b) ≤ _
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ bpos (by linarith)).mpr
    exact (mul_le_mul (le_refl _) (by linarith : (b:ℚ)-j ≤ b) (by linarith) (mul_nonneg cpos (Nat.cast_nonneg _))).trans
      (mul_le_mul_of_nonneg_right h bpos.le)
  have pLow : (98/99:ℚ)*θ ≤ p := lowFactor 1 _ (by norm_num) (by linarith) (by decide) (by linarith)
  have zLow : (97/99:ℚ)*θ ≤ z := lowFactor 2 _ (by norm_num) (by linarith) (by decide) (by linarith)
  have w := adjacent_fraction (b := b) (r := r) 0 (by omega) rb
  have e₂ := adjacent_fraction (b := b) (r := r) 1 (by omega) rb
  have e₃ := adjacent_fraction (b := b) (r := r) 2 (by omega) rb
  simp only [Nat.sub_zero,Nat.cast_zero,sub_zero] at w
  simp only [Nat.sub_sub,Nat.reduceAdd,Nat.cast_one,Nat.cast_ofNat] at e₂ e₃
  change (W:ℚ)=θ*U at w
  change (E₂:ℚ)=p*W at e₂
  change (E₃:ℚ)=z*E₂ at e₃
  let e2 := p*θ
  let e3 := z*e2
  have e2pos : 0≤e2 := mul_nonneg p₀ tpos
  have e3pos : 0≤e3 := mul_nonneg z₀ e2pos
  have v₂ : (E₂:ℚ)=e2*U := by rw [e₂,w]; dsimp [e2]; ring
  have v₃ : (E₃:ℚ)=e3*U := by rw [e₃,v₂]; dsimp [e3]; ring
  have lb₂ : 989/1000*θ^2 ≤ e2 := by
    have h := mul_le_mul_of_nonneg_right pLow tpos
    dsimp [e2]; nlinarith [sq_nonneg θ]
  have lb₃ : 969/1000*θ^3 ≤ e3 := by
    have q₂ := mul_le_mul_of_nonneg_right pLow tpos
    have q₃ := mul_le_mul zLow q₂ (by positivity) z₀
    dsimp [e3,e2]; nlinarith [pow_nonneg tpos 3]
  have e3hi : e3 ≤ (126/250)*e2 := mul_le_mul_of_nonneg_right (zHigh.trans upper.le) e2pos
  have e2hi : e2 ≤ (126/250)*θ := mul_le_mul_of_nonneg_right (pHigh.trans upper.le) tpos
  have e2lo : (7/100:ℚ) ≤ e2 := by nlinarith [mul_nonneg (sub_nonneg.mpr lower) (by linarith : 0≤θ+67/250)]
  have fixed (lhs rhs : ℚ) (a : lhs≤rhs) : lhs*U ≤ rhs*U := mul_le_mul_of_nonneg_right a u.le
  have smallQ : (g:ℚ) ≤ (1/20000:ℚ)*U := by
    have cast : (20000:ℚ)*g ≤ U := by exact_mod_cast small
    linarith
  have avoid (j : ℕ) := norm_avoid (b := b) (r := r) (by omega) rb j
  have lossD := avoid D
  change ((b-D).choose r : ℚ) ≤ (1-θ)^D*U at lossD
  have qsub := Nat.choose_le_choose r (Nat.sub_le b D)
  change _ ≤ U at qsub
  refine ⟨M,D,mpos,dpos,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3*(U+W)+g ≤ M*E₂
    have h := cut.le.trans (by
      calc (M:ℚ)*(989/1000)*θ^2 = (M:ℚ)*(989/1000*θ^2) := by ring
           _ ≤ M*e2 := mul_le_mul_of_nonneg_left lb₂ (Nat.cast_nonneg _))
    have h' := fixed _ _ h
    exact_mod_cast (show 3*((U:ℚ)+W)+g ≤ M*E₂ by rw [w,v₂]; linarith only [h',smallQ])
  · change D*(3*(U+W)+g) ≤ D*U+k*(U-(b-D).choose r)
    have h := fixed _ _ heart.le
    have dg := mul_le_mul_of_nonneg_left smallQ (Nat.cast_nonneg (α := ℚ) D)
    have a := mul_le_mul_of_nonneg_left (show (1-(1-θ)^D)*U ≤ (U:ℚ)-(b-D).choose r by linarith only [lossD])
      (by norm_num : (0:ℚ)≤100)
    have bnd := mul_le_mul_of_nonneg_right (show (100:ℚ) ≤ k by exact_mod_cast hk)
      (sub_nonneg.mpr (by exact_mod_cast qsub) : (0:ℚ) ≤ U-(b-D).choose r)
    have real : (D:ℚ)*(3*((U:ℚ)+W)+g) ≤ D*U+k*((U:ℚ)-(b-D).choose r) := by rw [w]; linarith only [h,dg,a,bnd]
    rw [← Nat.cast_sub qsub] at real; exact_mod_cast real
  · change g+(M-1).choose 2*(b-(D+1)).choose r ≤ E₃
    have h := fixed _ _ (cross.le.trans lb₃)
    have a := mul_le_mul_of_nonneg_left (avoid (D+1)) (Nat.cast_nonneg (α := ℚ) ((M-1).choose 2))
    change _ ≤ ((M-1).choose 2 : ℚ)*((1-θ)^(D+1)*U) at a
    exact_mod_cast (show (g:ℚ)+((M-1).choose 2 : ℚ)*(b-(D+1)).choose r ≤ E₃ by rw [v₃]; linarith only [h,a,smallQ])
  · change E₃ ≤ E₂
    have h := fixed _ _ (show e3≤e2 by linarith)
    exact_mod_cast (show (E₃:ℚ)≤E₂ by rwa [v₃,v₂])
  · change 3*W+E₃ ≤ 2*U
    have h := fixed _ _ (show 3*θ+e3 ≤ 2 by linarith)
    exact_mod_cast (show 3*(W:ℚ)+E₃ ≤ 2*U by rw [w,v₃]; linarith only [h])
  · change W+E₃ ≤ U
    have h := fixed _ _ (show θ+e3 ≤ 1 by linarith)
    exact_mod_cast (show (W:ℚ)+E₃ ≤ U by rw [w,v₃]; linarith only [h])
  · change 2*W+E₃ ≤ U+E₂
    have h := fixed _ _ (show 2*θ+e3 ≤ 1+e2 by linarith)
    exact_mod_cast (show 2*(W:ℚ)+E₃ ≤ U+E₂ by rw [w,v₃,v₂]; linarith only [h])

end Tau4Covering
