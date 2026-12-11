module

public import Tau4Covering.GeometricMoments
public import Tau4Covering.BoxCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The uniform geometric approximation of Lemma 7.1 -/

@[expose] public section

namespace Tau4Covering
open Finset

/-- The manuscript sets a binomial coefficient with negative top index to zero. -/
def signedBin (t : ℕ) (w : ℤ) : ℚ := if 0≤w then (w.toNat.choose t : ℚ) else 0

/-- The coordinate sum uses indices starting at one in the manuscript. -/
def geometricBox (t : ℕ) (W : ℤ) (ws : List ℕ) :=
  sumBox ws (fun j => signedBin t (W-ws.length-j))

/-- The box sum agrees with the combinatorial count ν for finite widths. -/
theorem geometricBox_eq_count {t : ℕ} (ht : 0<t) (W : ℤ) (ws : List ℕ) :
    geometricBox t W ws=(boxCount W.toNat (t+ws.length) ws : ℚ) := by
  induction ws generalizing W with
  | nil =>
    simp only [geometricBox,sumBox,List.length_nil,Nat.cast_zero,sub_zero,Nat.add_zero,box_nil]
    by_cases h : 0≤W
    · simp [signedBin,h]
    · have eq : W.toNat=0 := Int.toNat_of_nonpos (by omega)
      simp [signedBin,h,eq,Nat.choose_eq_zero_of_lt ht]
  | cons a xs ih =>
    change (∑ i ∈ range a, sumBox xs (fun j => signedBin t (W-((a::xs).length:ℤ)-(i+j:ℕ))))=_
    rw [List.length_cons,show t+(xs.length+1)=(t+xs.length)+1 by omega,box_succ,Nat.cast_sum]
    apply sum_congr rfl
    intro i hi
    have idx : (W-((i:ℤ)+1)).toNat=W.toNat-(i+1) := by omega
    rw [← idx,← ih]; unfold geometricBox
    apply sumBox_congr; intro j _; congr 1; omega

private theorem scale_identity {v t : ℕ} (ht : 0<t) (hv : t<v) (e : ℤ) (j w : ℕ)
    (indices : (w:ℤ)=v-e-j) :
    ((w.choose t : ℚ)) = binRatio v t^e * (binRatio v t)^j * binScaled v t w := by
  let ρ := binRatio v t
  have pos : 0<ρ := by dsimp [ρ,binRatio]; exact div_pos (sub_pos.mpr (by exact_mod_cast hv)) (by exact_mod_cast (show 0<v by omega))
  change _=ρ^e*ρ^j*((w.choose t : ℚ)*ρ^((w:ℤ)-v))
  rw [show (ρ^j:ℚ)=ρ^(j:ℤ) by simp]
  have exp := zpow_add₀ pos.ne' e (j:ℤ)
  have ex := zpow_add₀ pos.ne' (e+(j:ℤ)) ((w:ℤ)-v)
  rw [show e+(j:ℤ)+((w:ℤ)-v)=0 by omega,zpow_zero] at ex
  rw [exp] at ex
  calc _ = (w.choose t : ℚ)*1 := by ring
       _ = _ := by rw [ex]; ring

private theorem finite_box_upper {v t : ℕ} (ht : 0<t) (hv : t<v) (W : ℤ) (ws : List ℕ) :
    geometricBox t W ws ≤ binRatio v t^((ws.length:ℤ)-(W-v))*mass (binRatio v t) ws*(v.choose t : ℚ) := by
  let ρ := binRatio v t
  let e : ℤ := ws.length-(W-v)
  let C : ℚ := v.choose t
  have pos : 0<ρ := by dsimp [ρ,binRatio]; exact div_pos (sub_pos.mpr (by exact_mod_cast hv)) (by exact_mod_cast (show 0<v by omega))
  have p := zpow_pos pos e
  have each (j : ℕ) : signedBin t (W-ws.length-j) ≤ (ρ^e*C)*ρ^j := by
    let a : ℤ := W-ws.length-j
    by_cases h : 0≤a
    · have eq : (a.toNat:ℤ) = v-e-j := by rw [Int.toNat_of_nonneg h]; dsimp [a,e]; ring
      have scale := scale_identity ht hv e j a.toNat eq
      have upper := bin_scaled_upper ht hv a.toNat
      change signedBin t a ≤ _
      simp only [signedBin,h,ite_true]; rw [scale]
      change ρ^e*ρ^j*binScaled v t a.toNat ≤ _
      calc _ ≤ ρ^e*ρ^j*C := mul_le_mul_of_nonneg_left upper (mul_nonneg p.le (pow_nonneg pos.le _))
           _ = _ := by ring
    · change signedBin t a ≤ _; simp only [signedBin,h,ite_false]
      exact mul_nonneg (mul_nonneg p.le (Nat.cast_nonneg _)) (pow_nonneg pos.le _)
  have h := sumBox_mono ws (fun j _ => each j)
  rw [sumBox_scale] at h
  change _ ≤ ρ^e*mass ρ ws*C
  exact h.trans_eq (by change ρ^e*C*mass ρ ws=_; ring)

private theorem geometric_sum_bound {ρ : ℚ} (p : 0≤ρ) (less : ρ<1) (w : ℕ) :
    geometricSum ρ w ≤ 1/(1-ρ) := by
  have eq (n : ℕ) : geometricSum ρ n*(1-ρ)=1-ρ^n := by
    induction n with
    | zero => simp [geometricSum]
    | succ n ih =>
      change (∑ i ∈ range (n+1), ρ^i)*(1-ρ)=_
      rw [sum_range_succ,pow_succ]
      change (geometricSum ρ n+ρ^n)*(1-ρ)=_
      linear_combination ih
  apply (le_div_iff₀ (sub_pos.mpr less)).mpr
  rw [eq]; linarith only [pow_nonneg p w]

/-- An infinite interval can be truncated at W+1 because every subsequent
term has a negative top index. Its geometric factor remains 1/(1−ρ). -/
def boxWidths (W : ℤ) (dims : List (Option ℕ)) := dims.map (·.getD (W.toNat+1))

def geometricProduct (ρ : ℚ) (dims : List (Option ℕ)) :=
  (dims.map (fun d => d.elim (1/(1-ρ)) (geometricSum ρ))).prod

/-- Lemma 7.1(a), allowing arbitrary signed W and infinite coordinate intervals. -/
theorem geometric_box_upper {k v : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (W : ℤ) (dims : List (Option ℕ)) :
    let t := k-4
    let ρ := binRatio v t
    geometricBox t W (boxWidths W dims) ≤
      ρ^((dims.length:ℤ)-(W-v))*geometricProduct ρ dims*(v.choose t : ℚ) := by
  let t := k-4
  let ρ := binRatio v t
  have tpos : 0<t := by dsimp [t]; omega
  have tsmall : t<v := by dsimp [t]; omega
  have v₀ : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have pos : 0<ρ := div_pos (sub_pos.mpr (by exact_mod_cast tsmall)) v₀
  have less : ρ<1 := (div_lt_one v₀).mpr (by
    have h : (0:ℚ)<t := by exact_mod_cast tpos
    linarith)
  have bound : mass ρ (boxWidths W dims) ≤ geometricProduct ρ dims := by
    rw [mass_factor]
    induction dims with
    | nil => simp [boxWidths,geometricProduct]
    | cons d dims ih =>
      simp only [boxWidths,List.map_cons,List.prod_cons,geometricProduct] at ih ⊢
      have step := geometric_sum_bound pos.le less (W.toNat+1)
      have non (d : ℕ) : 0≤geometricSum ρ d := sum_nonneg (fun _ _ => pow_nonneg pos.le _)
      cases d with
      | none =>
        have nonneg := sumBox_nonneg (boxWidths W dims) (fun j => pow_nonneg pos.le j)
        change 0 ≤ mass ρ (boxWidths W dims) at nonneg
        rw [mass_factor] at nonneg
        exact mul_le_mul step ih nonneg (div_nonneg zero_le_one (sub_nonneg.mpr less.le))
      | some n => exact mul_le_mul_of_nonneg_left ih (non n)
  have h := finite_box_upper tpos tsmall W (boxWidths W dims)
  rw [show (boxWidths W dims).length=dims.length by simp [boxWidths]] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (zpow_pos pos _).le) (Nat.cast_nonneg _))

private theorem envelope_constant {k v : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    let t : ℚ := (k-4:ℕ)
    let σ := t/v
    (k:ℚ)*t*(12+57*σ+156*σ^2) ≤ 26*((v:ℚ)-(2*k+10))*(v-t)*σ^2 := by
  let t := k-4
  have hp : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have num : k*(12*v^2+57*v*t+156*t^2) ≤ 26*t*(v-(2*k+10))*(v-t) := by
    obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le hv
    dsimp [t]
    rw [ej,ei,show 1000+i-4=996+i by omega,show 11*(1000+i)-1=10999+11*i by omega,
      show 10999+11*i+j-(2*(1000+i)+10)=8989+9*i+j by omega,show 10999+11*i+j-(996+i)=10003+10*i+j by omega]
    ring_nf; omega
  have real : (k:ℚ)*(12*(v:ℚ)^2+57*v*t+156*(t:ℚ)^2) ≤ 26*t*((v:ℚ)-(2*k+10))*(v-t) := by
    have h₁ : 2*k+10 ≤ v := by omega
    have h₂ : t≤v := by dsimp [t]; omega
    exact_mod_cast num
  change (k:ℚ)*t*(12+57*((t:ℚ)/v)+156*((t:ℚ)/v)^2) ≤ 26*((v:ℚ)-(2*k+10))*(v-t)*((t:ℚ)/v)^2
  field_simp [hp.ne']
  nlinarith only [mul_le_mul_of_nonneg_right real (Nat.cast_nonneg (α := ℚ) t)]

/-- Turn weighted first- and second-moment estimates into a relative loss
after clearing the positive denominator of the pointwise binomial bound. -/
private theorem integrate_error {D σ C k t M A B Y : ℚ} (d : 0<D) (s : 0<σ)
    (c : 0≤C) (kk : 0≤k) (tt : 0≤t) (mass₀ : 0≤M)
    (first : σ*A ≤ 3*M) (second : σ^2*B ≤ 12*M)
    (point : 2*D*(C*M-Y) ≤ t*C*(B+19*A+156*M))
    (num : k*t*(12+57*σ+156*σ^2) ≤ 26*D*σ^2) : (k-13)*C*M ≤ k*Y := by
  have mom : σ^2*(B+19*A+156*M) ≤ (12+57*σ+156*σ^2)*M := by
    have := mul_le_mul_of_nonneg_left first s.le; linarith
  have price := mul_le_mul_of_nonneg_right num (mul_nonneg c mass₀)
  have cert := mul_le_mul_of_nonneg_left mom (mul_nonneg (mul_nonneg kk tt) c)
  have kernel := mul_le_mul_of_nonneg_left point (mul_nonneg kk (sq_nonneg σ))
  apply le_of_mul_le_mul_left (a := 2*D*σ^2) _ (mul_pos (by linarith) (sq_pos_of_pos s))
  linarith

/-- Lemma 7.1(b). Multiplication by k expresses the relative error 13/k
without subtracting natural numbers. -/
theorem geometric_box_lower {k v : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (W : ℤ)
    (ws : List ℕ) (arity : ws.length ≤ 3) (width : ws.sum ≤ 2*k)
    (lo : -12 ≤ (ws.length:ℤ)-(W-v)) (hi : (ws.length:ℤ)-(W-v) ≤ 10) :
    let t := k-4
    let ρ := binRatio v t
    ((k:ℚ)-13)*(ρ^((ws.length:ℤ)-(W-v))*mass ρ ws*(v.choose t : ℚ)) ≤
      k*geometricBox t W ws := by
  let t := k-4
  let h := 2*k+10
  let ρ := binRatio v t
  let σ : ℚ := (t:ℚ)/v
  let D : ℚ := ((v:ℚ)-h)*((v:ℚ)-t)
  let C : ℚ := v.choose t
  let e : ℤ := ws.length-(W-v)
  let w (j : ℕ) := ((v:ℤ)-e-j).toNat
  let Y := sumBox ws (fun j => ρ^j*binScaled v t (w j))
  have tv : t<v := by dsimp [t]; omega
  have ht : 0<t := by dsimp [t]; omega
  have room : t+h<v := by dsimp [t,h]; omega
  have vp : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have t₀ : (0:ℚ)<t := by exact_mod_cast ht
  have kp : (0:ℚ)≤k := Nat.cast_nonneg _
  have rp : 0<ρ := div_pos (sub_pos.mpr (by exact_mod_cast tv)) vp
  have sp : 0<σ := div_pos t₀ vp
  have sid : 1-ρ=σ := by dsimp [ρ,σ,binRatio]; field_simp; ring
  have less : ρ<1 := by linarith
  have dpos : 0<D := mul_pos (sub_pos.mpr (by exact_mod_cast (show h<v by omega))) (sub_pos.mpr (by exact_mod_cast tv))
  have cp : 0≤C := Nat.cast_nonneg _
  have ep : 0<ρ^e := zpow_pos rp e
  have idx (j : ℕ) (hj : j≤ws.sum) : (w j : ℤ)=v-e-j := by
    change (((v:ℤ)-e-j).toNat:ℤ)=_; apply Int.toNat_of_nonneg; dsimp [e]; omega
  have east : (e:ℚ) ≤ 10 := by exact_mod_cast hi
  have west : (-12:ℚ) ≤ e := by exact_mod_cast lo
  have eqq : (e:ℚ)*((e:ℚ)-1) ≤ 156 := by nlinarith [mul_nonneg (sub_nonneg.mpr west) (sub_nonneg.mpr east)]
  have out : geometricBox t W ws=ρ^e*Y := by
    unfold geometricBox; rw [← sumBox_scale]
    apply sumBox_congr; intro j hj
    have ax := idx j hj
    have eq : W-ws.length-j=(w j : ℤ) := by dsimp [e] at ax; omega
    rw [eq,signedBin]; simp only [Int.natCast_nonneg,ite_true,Int.toNat_natCast]
    rw [scale_identity ht tv e j (w j) ax]
    ring
  have point (j : ℕ) (hj : j≤ws.sum) :
      2*D*C*ρ^j ≤ 2*D*(ρ^j*binScaled v t (w j))+
        (t*C)*(ρ^j*(156+19*(j:ℚ)+(j:ℚ)^2)) := by
    have ax := idx j hj
    have bound := bin_scaled_lower ht room (w j) (by dsimp [e,h] at *; omega)
    have diff : (v:ℚ)-(w j:ℚ)=(e:ℚ)+j := by exact_mod_cast (show (v:ℤ)-(w j:ℤ)=e+j by omega)
    rw [diff] at bound
    change 2*((v:ℚ)-h)*((v:ℚ)-t)*(C-binScaled v t (w j)) ≤ t*((e:ℚ)+j)*((e:ℚ)+j-1)*C at bound
    rw [show 2*((v:ℚ)-h)*((v:ℚ)-t)=2*D by dsimp [D]; ring] at bound
    have pol : ((e:ℚ)+j)*(e+j-1) ≤ 156+19*(j:ℚ)+(j:ℚ)^2 := by
      nlinarith only [eqq,mul_nonneg (sub_nonneg.mpr east) (Nat.cast_nonneg (α := ℚ) j)]
    have asym := mul_le_mul_of_nonneg_right pol (mul_nonneg t₀.le cp)
    have integrated : 2*D*C ≤ 2*D*binScaled v t (w j)+(t*C)*(156+19*(j:ℚ)+(j:ℚ)^2) := by
      linarith only [bound,asym]
    have integrate := mul_le_mul_of_nonneg_left integrated (pow_nonneg rp.le j)
    linarith only [integrate]
  have sums := sumBox_mono ws point
  rw [sumBox_scale,sumBox_add,sumBox_scale,sumBox_scale] at sums
  have mon := weighted_quadratic ws ρ 156 19 1
  simp only [one_mul] at mon
  rw [mon] at sums
  change 2*D*C*mass ρ ws ≤ 2*D*Y+t*C*(156*mass ρ ws+19*firstMoment ρ ws+secondMoment ρ ws) at sums
  have gm := geometric_moments rp.le less ws
  rw [sid] at gm
  have mass₀ : 0≤mass ρ ws := sumBox_nonneg ws (fun j => pow_nonneg rp.le j)
  have ar : (ws.length:ℚ)≤3 := by exact_mod_cast arity
  have sz₀ : (0:ℚ)≤ws.length := Nat.cast_nonneg _
  have first := gm.1.trans (mul_le_mul_of_nonneg_right ar mass₀)
  have sq : (ws.length:ℚ)*(ws.length+1) ≤ 12 := by nlinarith [mul_nonneg (sub_nonneg.mpr ar) (by linarith : 0≤(ws.length:ℚ)+4)]
  have second := gm.2.trans (mul_le_mul_of_nonneg_right sq mass₀)
  have num := envelope_constant hk hv
  change (k:ℚ)*t*(12+57*σ+156*σ^2) ≤ 26*((v:ℚ)-(2*k+10))*(v-t)*σ^2 at num
  have numeric : (k:ℚ)*t*(12+57*σ+156*σ^2) ≤ 26*D*σ^2 := by
    simpa [D,h,Nat.cast_add,Nat.cast_mul,mul_assoc] using num
  have final := integrate_error (Y := Y) dpos sp cp kp t₀.le mass₀ first second (by linarith only [sums]) numeric
  have scaled := mul_le_mul_of_nonneg_left final ep.le
  change ((k:ℚ)-13)*(ρ^e*mass ρ ws*C) ≤ k*geometricBox t W ws
  rw [out]; linarith only [scaled]

end Tau4Covering
