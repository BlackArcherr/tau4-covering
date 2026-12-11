module

public import Tau4Covering.GeometricBounds
public import Tau4Covering.GeometricBox
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The three numerical margins in §8.2 -/

@[expose] public section

namespace Tau4Covering
open Finset

private theorem ratio_range {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) :
    10/11 < binRatio v (k-4) ∧ binRatio v (k-4)<1 := by
  have pos : (0:ℚ)<v := by exact_mod_cast (show 0<v by omega)
  have cut : ((k-4 : ℕ):ℚ)=k-4 := by rw [Nat.cast_sub (by omega : 4≤k)]; norm_num
  have cap : (11:ℚ)*k≤v+1 := by exact_mod_cast (show 11*k≤v+1 by omega)
  have low : (1000:ℚ)≤k := by exact_mod_cast hk
  unfold binRatio; rw [cut]
  exact ⟨(lt_div_iff₀ pos).mpr (by linarith),(div_lt_iff₀ pos).mpr (by linarith)⟩

private theorem geom_positive {ρ : ℚ} (p : 0<ρ) {k : ℕ} (hk : 0<k) : 0<geometricSum ρ k :=
  sum_pos (fun i _ => pow_pos p i) (nonempty_range_iff.mpr hk.ne')

private theorem short_average {ρ : ℚ} (p : 0<ρ) (one : ρ≤1) {k x num den : ℕ}
    (hk : 0<k) (xy : x≤k) (scale : num*k≤den*x) :
    (num:ℚ)*geometricSum ρ k ≤ den*geometricSum ρ x := by
  have h := geometric_prefix_average p.le one xy
  have rat : (num:ℚ)*k≤den*x := by exact_mod_cast scale
  have g : 0≤geometricSum ρ k := (geom_positive p hk).le
  have K : (0:ℚ)<k := by exact_mod_cast hk
  apply le_of_mul_le_mul_left (a := (k:ℚ)) _ K
  calc _ = ((num:ℚ)*k)*geometricSum ρ k := by ring
       _ ≤ (den*x)*geometricSum ρ k := mul_le_mul_of_nonneg_right rat g
       _ = (den:ℚ)*(x*geometricSum ρ k) := by ring
       _ ≤ (den:ℚ)*(k*geometricSum ρ x) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
       _ = _ := by ring

private theorem charge {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) (d : ℕ) (ws : List ℕ)
    (arity : ws.length≤3) (width : ws.sum≤2*k) (cap : ws.length+d≤10) :
    let ρ := binRatio v (k-4)
    (987/1000:ℚ)*(ρ^(ws.length+d)*(ws.map (geometricSum ρ)).prod*(v.choose (k-4):ℚ)) ≤
      geometricBox (k-4) ((v:ℤ)-d) ws := by
  let ρ := binRatio v (k-4)
  have h := geometric_box_lower hk hv ((v:ℤ)-d) ws arity width (by omega) (by omega)
  dsimp only at h
  rw [show (ws.length:ℤ)-(((v:ℤ)-d)-v)=(ws.length+d:ℕ) by omega,zpow_natCast,mass_factor] at h
  have K : (1000:ℚ)≤k := by exact_mod_cast hk
  have p := (ratio_range hk hv).1
  have rp : 0<ρ := by change 10/11<ρ at p; linarith
  have nonneg : 0≤(ws.map (geometricSum ρ)).prod := by
    apply List.prod_nonneg; intro z hz; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact sum_nonneg (fun i _ => pow_nonneg rp.le i)
  let A := ρ^(ws.length+d)*(ws.map (geometricSum ρ)).prod*(v.choose (k-4):ℚ)
  have a : 0≤A := mul_nonneg (mul_nonneg (pow_nonneg rp.le _) nonneg) (Nat.cast_nonneg _)
  have m := mul_le_mul_of_nonneg_right (show (987/1000:ℚ)*k≤k-13 by linarith) a
  change ((k:ℚ)-13)*A≤k*_ at h
  change 987/1000*A≤_
  apply le_of_mul_le_mul_left (a := (k:ℚ)) _ (by linarith)
  calc _ = (987/1000*k)*A := by ring
       _ ≤ _ := m.trans h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
/-- The ratios for P1, P2 and Q are respectively greater than 1.22, 55
and 1.68, with the original common denominator. -/
theorem structural_test_ratios {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) :
    let t := k-4
    let ρ := binRatio v t
    let den := 3*ρ^2*(geometricSum ρ k)^2*(v.choose t:ℚ)
    (122/100:ℚ)*den < geometricBox t (v:ℤ) [k-5,5,k] ∧
    55*den < ∑ i ∈ range (k-4), geometricBox t ((v:ℤ)-4) [i+1,k] ∧
    (168/100:ℚ)*den < ∑ i ∈ range 8, geometricBox t ((v:ℤ)-(i+1:ℕ)) [k-8,k-8] := by
  let t := k-4; let ρ := binRatio v t; let G := geometricSum ρ
  let U : ℚ := v.choose t
  obtain ⟨low,one⟩ := ratio_range hk hv
  change 10/11<ρ at low; change ρ<1 at one
  have rp : 0<ρ := by linarith
  have gp : 0<G k := geom_positive rp (by omega)
  have up : 0<U := by dsimp [U]; exact_mod_cast (Nat.choose_pos (by dsimp [t]; omega) : 0<v.choose t)
  let base := ρ^2*(G k)^2*U
  have bp : 0<base := mul_pos (mul_pos (sq_pos_of_pos rp) (sq_pos_of_pos gp)) up
  have sh (a : ℕ) (ha : a≤8) : ((1000-a:ℕ):ℚ)/1000 * G k ≤ G (k-a) := by
    have sc : (1000-a)*k ≤ 1000*(k-a) := by
      rw [Nat.sub_mul,Nat.mul_sub,Nat.mul_comm a  k,Nat.mul_comm 1000 a]
      rw [Nat.mul_comm a 1000]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right a hk) _
    have h := short_average (ρ := ρ) rp one.le (by omega : 0<k) (Nat.sub_le k a) sc
    change ((1000-a:ℕ):ℚ)*G k ≤ (1000:ℚ)*G (k-a) at h
    linarith
  have d5 := sh 5 (by decide); have d8 := sh 8 (by decide)
  change (995/1000:ℚ)*G k ≤ G (k-5) at d5
  change (992/1000:ℚ)*G k ≤ G (k-8) at d8
  have g5 : 5*ρ^2 ≤ G 5 := by
    change _ ≤ ∑ j ∈ range 5, ρ^j
    simp [sum_range_succ]; nlinarith only [mul_nonneg (sq_nonneg (1-ρ)) (show 0≤ρ^2+3*ρ+1 by positivity)]
  have l3 := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤10/11) low.le 3
  have l4 := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤10/11) low.le 4
  have p1 := charge hk hv 0 [k-5,5,k] (by simp) (by simp; omega) (by simp)
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Nat.add_zero,Int.ofNat_zero,sub_zero,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at p1
  change (987/1000:ℚ)*(ρ^3*(G (k-5)*(G 5*G k))*U) ≤ _ at p1
  have p1price : (122/100:ℚ)*3 < (987/1000)*(995/1000)*5*ρ^3 := by linarith only [l3]
  let row (i : ℕ) := geometricBox t ((v:ℤ)-4) [i+1,k]
  have p2row (i : ℕ) (hi : i<495) : (987/1000:ℚ)*ρ^4/2*base ≤ row (k-499+i) := by
    let x := k-499+i+1
    have mid : 1*k≤2*x := by dsimp [x]; omega
    have avg := short_average (ρ := ρ) rp one.le (by omega : 0<k) (by dsimp [x]; omega : x≤k) mid
    have px := charge hk hv 4 [x,k] (by simp) (by simp; dsimp [x]; omega) (by simp)
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at px
    change 987/1000*(ρ^6*(G x*G k)*U) ≤ row (k-499+i) at px
    change (1:ℚ)*G k ≤ 2*G x at avg
    apply le_trans _ px
    calc _ = 987/1000*(ρ^6*((G k/2)*G k)*U) := by dsimp [base]; ring
         _ ≤ _ := by gcongr; linarith
  have p2price : (55:ℚ)*3 < 495*((987/1000)*ρ^4/2) := by linarith only [l4]
  have p2sum := sum_le_sum (s := range 495) (fun i h => p2row i (mem_range.mp h))
  rw [sum_const,card_range,nsmul_eq_mul] at p2sum
  have init : 0≤∑ i ∈ range (k-499), row i := by
    apply sum_nonneg; intro i _; apply sumBox_nonneg; intro j; unfold signedBin; split <;> positivity
  have qrow (i : ℕ) (hi : i<8) :
      987/1000*(992/1000)^2*base*(10/11:ℚ)^(i+1) ≤ geometricBox t ((v:ℤ)-(i+1:ℕ)) [k-8,k-8] := by
    have q := charge hk hv (i+1) [k-8,k-8] (by simp) (by simp; omega) (by simp; omega)
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at q
    change 987/1000*(ρ^(2+(i+1))*(G (k-8)*G (k-8))*U) ≤ _ at q
    have L := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤10/11) low.le (i+1)
    apply le_trans _ q
    rw [pow_add ρ 2 (i+1)]
    calc _ = 987/1000*((ρ^2*(10/11:ℚ)^(i+1))*((992/1000*G k)*(992/1000*G k))*U) := by dsimp [base]; ring
         _ ≤ _ := by
           have dpos : 0≤(992/1000:ℚ)*G k := by positivity
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
             (mul_le_mul (mul_le_mul_of_nonneg_left L (sq_nonneg _))
               (mul_le_mul d8 d8 dpos (dpos.trans d8)) (mul_nonneg dpos dpos)
               (mul_nonneg (sq_nonneg _) (pow_nonneg rp.le _))) up.le) (by norm_num : (0:ℚ)≤987/1000)
  have qsum := sum_le_sum (s := range 8) (fun i h => qrow i (mem_range.mp h))
  rw [← mul_sum] at qsum
  have qfactor : 168/100*3 < (987/1000:ℚ)*(992/1000)^2*∑ i ∈ range 8, (10/11:ℚ)^(i+1) := by norm_num [sum_range_succ]
  change 122/100*(3*ρ^2*(G k)^2*U)<_ ∧ 55*(3*ρ^2*(G k)^2*U)<_ ∧ 168/100*(3*ρ^2*(G k)^2*U)<_
  refine ⟨?_,?_,?_⟩
  · apply lt_of_lt_of_le _ p1
    calc _ = (122/100*3)*base := by dsimp [base]; ring
         _ < _ := mul_lt_mul_of_pos_right p1price bp
         _ = 987/1000*(ρ^3*((995/1000*G k)*(5*ρ^2*G k))*U) := by dsimp [base]; ring
         _ ≤ _ := by
           have h₁ := mul_le_mul_of_nonneg_right g5 gp.le
           have h₂ := mul_le_mul d5 h₁ (by positivity) (le_trans (by positivity) d5)
           exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
             (mul_le_mul_of_nonneg_left h₂ (pow_nonneg rp.le _)) up.le) (by norm_num)
  · change _ < ∑ i ∈ range (k-4), row i
    rw [show k-4=k-499+495 by omega,sum_range_add]
    have m := mul_lt_mul_of_pos_right p2price bp
    change _ < 495*(987/1000*ρ^4/2)*base at m
    dsimp [base] at m p2sum; norm_num at p2sum; linarith
  · calc
      _ = (168/100*3)*base := by dsimp [base]; ring
      _ < _ := mul_lt_mul_of_pos_right qfactor bp
      _ = (987/1000*(992/1000)^2*base)*∑ i ∈ range 8, (10/11:ℚ)^(i+1) := by ring
      _ ≤ _ := qsum

end Tau4Covering
