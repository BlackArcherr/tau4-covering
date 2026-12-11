module

public import Tau4Covering.AnalyticDefects
public import Tau4Covering.StabilityNumbers
public import Tau4Covering.DefectNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The 0.11 and 0.004 estimates for a unit defect and the remaining N4 budget -/

@[expose] public section

namespace Tau4Covering
open Finset

private theorem rational_G_bound {ρ : ℚ} (p : 0<ρ) (less : ρ<1) (k : ℕ) :
    (632/1000:ℚ)*min (k:ℚ) (1/(1-ρ)) ≤ geometricSum ρ k := by
  have rp : (0:ℝ)<(ρ:ℝ) := by exact_mod_cast p
  have rl : (ρ:ℝ)<1 := by exact_mod_cast less
  have h := (geometric_exponential_bounds rp rl k).2.2.2
  rw [realGeom_rat] at h; apply (Rat.cast_le (K := ℝ)).mp; push_cast; exact h

private theorem decay_one {ρ : ℚ} (p : 0<ρ) (less : ρ<1) {k : ℕ} (big : 1≤k*(1-ρ)) :
    ρ^(k+1)<37/100 := by
  let r : ℝ := ρ; let s := 1-r
  have rp : 0<r := by dsimp [r]; exact_mod_cast p
  have rl : r<1 := by dsimp [r]; exact_mod_cast less
  have h : (1:ℝ)≤k*s := by dsimp [s,r]; exact_mod_cast big
  have e : r≤Real.exp (-s) := by have := Real.add_one_le_exp (-s); dsimp [s] at this; linarith
  have q := pow_le_pow_left₀ rp.le e k
  rw [← Real.exp_nat_mul] at q
  have ex := Real.exp_le_exp.mpr (show (k:ℝ)*(-s)≤ -1 by linarith)
  have last : r^(k+1)≤r^k := pow_le_pow_of_le_one rp.le rl.le (by omega)
  have m : r^(k+1)<37/100 := by linarith [Real.exp_neg_one_lt_d9]
  apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact m

theorem unit_defect_margins {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) :
    let t := k-4
    let ρ := binRatio v t
    let lam := (k:ℚ)*(1-ρ)
    let T := referenceTail v k
    let D := pointLoss v k
    let η := tailBound v k 1
    let U := v.choose t
    (1≤lam → 100*η < 100*T+11*D) ∧ (lam<1 → 250*η<250*T+D) ∧
    19*U+10*(v-1).choose t < 5*T := by
  let t := k-4; let ρ := binRatio v t; let σ := 1-ρ; let G := geometricSum ρ
  let U := v.choose t; let D := pointLoss v k; let T := referenceTail v k; let η := tailBound v k 1
  have tv : t<v := by dsimp [t]; omega
  have tp : 0<t := by dsimp [t]; omega
  have vp : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have up : (0:ℚ)<U := by dsimp [U]; exact_mod_cast Nat.choose_pos tv.le
  have K : (1000:ℚ)≤k := by exact_mod_cast hk
  have r₀ : 10/11<ρ := by
    have cap : (11:ℚ)*t<v := by exact_mod_cast (show 11*t<v by dsimp [t]; omega)
    apply (lt_div_iff₀ vp).mpr; linarith
  have r₁ : ρ<1 := by
    have h : (0:ℚ)<t := by exact_mod_cast tp
    apply (div_lt_iff₀ vp).mpr; linarith
  have rp : 0<ρ := by linarith
  have sp : 0<σ := sub_pos.mpr r₁
  have sp₁ : σ<1/11 := by dsimp [σ]; linarith
  let M := min (k:ℚ) (1/σ)
  have mp : 0<M := lt_min (by linarith) (one_div_pos.mpr sp)
  have gp := rational_G_bound rp r₁ k; change 632/1000*M≤G k at gp
  have lower := geometric_box_lower hk hv (v:ℤ) [k,k] (by simp) (by simp; omega) (by simp) (by simp)
  have eq := geometricBox_eq_count tp (v:ℤ) [k,k]
  simp only [Int.toNat_natCast,List.length_cons,List.length_nil,Nat.reduceAdd,show t+2=k-2 by dsimp [t]; omega] at eq
  change geometricBox t (v:ℤ) [k,k]=(D:ℚ) at eq
  simp only [mass_factor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,List.length_cons,List.length_nil,Nat.reduceAdd,
    Int.sub_self,sub_zero,Nat.cast_ofNat,zpow_ofNat] at lower
  change ((k:ℚ)-13)*(ρ^2*(G k*G k)*U)≤k*geometricBox t (v:ℤ) [k,k] at lower; rw [eq] at lower
  have scaled := mul_le_mul_of_nonneg_right (show (987/1000:ℚ)*k≤k-13 by linarith)
    (show 0≤ρ^2*(G k*G k)*U by rw [← sq]; positivity)
  have d₁ : 987/1000*(ρ^2*(G k)^2*U)≤D := by
    apply le_of_mul_le_mul_left (a := (k:ℚ)) _ (by linarith)
    linarith only [scaled,lower]
  have r₂ := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤10/11) r₀.le 2
  have g₂ := pow_le_pow_left₀ (by positivity : 0≤632/1000*M) gp 2
  have bound := mul_le_mul_of_nonneg_right (mul_le_mul r₂ g₂ (sq_nonneg _) (sq_nonneg _)) up.le
  have mpositive := mul_pos (sq_pos_of_pos mp) up
  have price : (32/100:ℚ)*M^2*U<D := by linarith only [bound,d₁,mpositive]
  let w := v-k
  have upper := geometric_box_upper hk hv (w:ℤ) [some w]
  simp only [boxWidths,List.map_cons,List.map_nil,Option.getD_some] at upper
  have eqW := geometricBox_eq_count tp (w:ℤ) [w]
  simp only [Int.toNat_natCast,List.length_cons,List.length_nil,Nat.reduceAdd,show t+1=k-3 by dsimp [t]; omega] at eqW
  rw [box_single _ _ _ (le_refl _),Nat.sub_self,Nat.choose_eq_zero_of_lt (by omega : 0<k-3),Nat.sub_zero] at eqW
  have exponent : (1:ℤ)-((w:ℤ)-v)=(k+1:ℕ) := by dsimp [w]; omega
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_one,exponent,zpow_natCast,
    geometricProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Option.elim_some] at upper
  change geometricBox t (w:ℤ) [w] ≤ ρ^(k+1)*G w*U at upper; rw [eqW] at upper
  have GW : G w≤1/σ := (le_div_iff₀ sp).mpr (by
    have e := geom_sum_mul_neg ρ w
    change G w*σ=1-ρ^w at e; linarith [pow_nonneg rp.le w])
  have cmp : (w.choose (k-3):ℚ)*σ≤ρ^(k+1)*U := by
    have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ sp).mp GW) (mul_nonneg (pow_nonneg rp.le (k+1)) up.le)
    have h' := mul_le_mul_of_nonneg_right upper sp.le; linarith
  change (1≤k*σ → 100*η<100*T+11*D) ∧ (k*σ<1 → 250*η<250*T+D) ∧ _
  refine ⟨?_,?_,?_⟩
  · intro high
    have m : M=1/σ := min_eq_right ((div_le_iff₀ sp).mpr high)
    rw [m] at price
    have unit : (32/100:ℚ)*U < (D:ℚ)*σ^2 := by
      have hh := mul_lt_mul_of_pos_right price (sq_pos_of_pos sp)
      convert hh using 1; field_simp
    have loss := mul_le_mul_of_nonneg_right cmp sp.le
    have endstep := mul_lt_mul (decay_one rp r₁ high) sp₁.le (by positivity : 0<σ) (by norm_num : (0:ℚ)≤37/100)
    have bound := mul_lt_mul_of_pos_right endstep up
    have gap : 100*(w.choose (k-3):ℚ)<11*D := by
      apply lt_of_mul_lt_mul_right (a := σ^2) _ (sq_nonneg _)
      linarith only [unit,loss,bound]
    have gap' : 100*w.choose (k-3)<11*D := by exact_mod_cast gap
    have m := Nat.choose_le_choose (k-3) (show w≤v-1 by dsimp [w]; omega)
    have cap : η≤(v-1).choose (k-3) := by simp [η,tailBound]
    dsimp [T,referenceTail]; dsimp [w] at gap' m; omega
  · intro small
    have m : M=k := min_eq_left ((le_div_iff₀ sp).mpr small.le)
    rw [m] at price
    have factor := mul_le_mul_of_nonneg_right K (mul_nonneg (Nat.cast_nonneg k) up.le)
    have m₀ : (0:ℚ)<k*U := mul_pos (by linarith) up
    have strict : (250:ℚ)*k*U<D := by linarith only [price,factor,m₀]
    have strict' : 250*(k*U)<D := by exact_mod_cast (show (250:ℚ)*(k*U)<D by linarith only [strict])
    have cap : η ≤ k*U := (show η≤k*(v-2).choose t by simp [η,tailBound,t]).trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le v 2)))
    omega
  · have tail := (stability_tail_bounds hk hv).1; change 9*(v-1).choose t≤T at tail
    have id := Nat.choose_mul_succ_eq (v-1) t
    rw [show v-1+1=v by omega] at id
    have rat : ((v-1).choose t:ℚ)=ρ*U := by
      have eq : ((v-1).choose t:ℚ)*v=U*((v:ℚ)-t) := by
        rw [← Nat.cast_sub tv.le]; exact_mod_cast id
      dsimp [ρ,binRatio]; field_simp; linarith
    have h := mul_lt_mul_of_pos_right r₀ up
    have tight : 10*U<11*(v-1).choose t := by
      apply (Nat.cast_lt (α := ℚ)).mp; push_cast; linarith only [h,rat]
    change 19*U+10*(v-1).choose t<5*T; omega

end Tau4Covering
