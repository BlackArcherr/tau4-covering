module

public import Tau4Covering.StructuralRatios
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! # The two normalized petal comparisons of §8.3 -/

@[expose] public section

namespace Tau4Covering
open Finset

def defectCoefficient (c : ℕ) : ℚ := if c=2 then 1/2 else 5/4

private theorem exp_five_nine : (364:ℝ)<Real.exp (59/10) := by
  have a : (271828/100000:ℝ)≤Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have b : (19/20:ℝ)≤Real.exp (-1/20) := by linarith [Real.add_one_le_exp (-1/20)]
  have l := mul_le_mul (pow_le_pow_left₀ (by norm_num) a 6) (pow_le_pow_left₀ (by norm_num) b 2)
    (by norm_num : (0:ℝ)≤(19/20)^2) (pow_nonneg (Real.exp_pos 1).le _)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add] at l
  norm_num at l
  linarith

private theorem geometric_at_six {ρ : ℚ} (p : 0<ρ) (one : ρ<1) {k : ℕ} (hk : 0<k)
    (small : k*(1-ρ)<6) : (166/1000:ℚ)*k < geometricSum ρ k := by
  let r : ℝ := ρ; let σ := 1-r
  have rp : 0<r := by dsimp [r]; exact_mod_cast p
  have r₁ : r<1 := by dsimp [r]; exact_mod_cast one
  have kpos : (0:ℝ)<k := by exact_mod_cast hk
  have s : 0<σ := sub_pos.mpr r₁
  have cap : (k:ℝ)*σ<6 := by dsimp [σ,r]; exact_mod_cast small
  have z₀ : 0≤(k:ℝ)*σ/6 := by positivity
  have z₁ : (k:ℝ)*σ/6≤1 := by linarith
  let z := (k:ℝ)*σ/6
  have chord : Real.exp ((1-z)*0+z*(-6)) ≤ (1-z)*Real.exp 0+z*Real.exp (-6) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by dsimp [z]; linarith) z₀ (by ring)
  rw [mul_zero,zero_add,Real.exp_zero,mul_one,show z*(-6)=-σ*k by dsimp [z]; ring] at chord
  have exp6 : Real.exp (-6)<1/364 := by
    rw [Real.exp_neg,inv_eq_one_div]; apply one_div_lt_one_div_of_lt (by norm_num)
    exact exp_five_nine.trans (Real.exp_lt_exp.mpr (by norm_num))
  have lift := mul_le_mul_of_nonneg_left exp6.le z₀
  have env := (geometric_exponential_bounds rp r₁ k).1
  change (1-Real.exp (-σ*k))/σ≤realGeom r k at env
  have env' := (div_le_iff₀ s).mp env
  have m : (166/1000:ℝ)*k<realGeom r k := by
    apply lt_of_mul_lt_mul_right (a := σ) (by dsimp [z] at chord lift; linarith only [chord,lift,env',mul_pos kpos s]) s.le
  rw [realGeom_rat] at m
  apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact m

private theorem high_mass {ρ : ℚ} (p : 0<ρ) (one : ρ<1) {k : ℕ} (hk : 1000≤k)
    (high : 6≤k*(1-ρ)) :
    (9945/10000:ℚ) < ((1-ρ)*geometricSum ρ (k-15))^2 := by
  let r : ℝ := ρ; let σ := 1-r
  have rp : 0<r := by dsimp [r]; exact_mod_cast p
  have r₁ : r<1 := by dsimp [r]; exact_mod_cast one
  have s : 0<σ := sub_pos.mpr r₁
  have cap : (6:ℝ)≤k*σ := by dsimp [σ,r]; exact_mod_cast high
  have kp : (1000:ℝ)≤k := by exact_mod_cast hk
  have frac : (59/10:ℝ)≤σ*(k-15:ℕ) := by
    rw [Nat.cast_sub (by omega : 15≤k)]; push_cast
    have := mul_nonneg (show (0:ℝ)≤k/60-15 by linarith) s.le
    linarith
  have expneg : Real.exp (-σ*(k-15:ℕ))<1/364 := by
    rw [neg_mul,Real.exp_neg,inv_eq_one_div]; apply one_div_lt_one_div_of_lt (by norm_num)
    exact exp_five_nine.trans_le (Real.exp_le_exp.mpr frac)
  have env := (geometric_exponential_bounds rp r₁ (k-15)).1
  change (1-Real.exp (-σ*(k-15:ℕ)))/σ≤realGeom r (k-15) at env
  have bound : 1-1/364 < σ*realGeom r (k-15) := by have := (div_le_iff₀ s).mp env; linarith
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1-1/364) bound.le 2
  have m : (9945/10000:ℝ)<(σ*realGeom r (k-15))^2 := by linarith only [sq]
  rw [realGeom_rat] at m; dsimp [σ,r] at m
  apply (Rat.cast_lt (K := ℝ)).mp; push_cast; exact m

private theorem sum_monotone_ratio {a b : ℚ} (a₀ : 0≤a) (ab : a≤b) (w : ℕ) :
    geometricSum a w ≤ geometricSum b w := sum_le_sum (fun i _ => pow_le_pow_left₀ a₀ ab i)

private theorem sum_le_width {ρ : ℚ} (p : 0≤ρ) (one : ρ≤1) (w : ℕ) : geometricSum ρ w ≤ w := by
  have h := sum_le_sum (s := range w) (fun (i : ℕ) (_ : i ∈ range w) => pow_le_one₀ p one (n := i))
  simpa [geometricSum] using h

/-- All 14 discrete petal defects, on the full dense branch. The elementary
polynomial bound is checked at the rational endpoint 10/11. -/
theorem dense_defect_polynomial {ρ : ℚ} (lo : 10/11≤ρ) (one : ρ≤1) {c : ℕ} (c₀ : 2≤c) (c₁ : c≤15) :
    (37/2000:ℚ)*geometricSum ρ (c-1) ≤ ρ^(c-1)*(geometricSum ρ (c+1)-2-defectCoefficient c) := by
  have cert : (37/2000:ℚ)*(c-1:ℕ) ≤ (10/11:ℚ)^(c-1)*(geometricSum (10/11) (c+1)-2-defectCoefficient c) := by
    interval_cases c <;> norm_num [geometricSum,defectCoefficient,sum_range_succ]
  have nonneg : 0≤geometricSum (10/11) (c+1)-2-defectCoefficient c := by
    apply nonneg_of_mul_nonneg_right (a := (10/11:ℚ)^(c-1)) _ (by positivity)
    exact (by positivity : 0≤(37/2000:ℚ)*(c-1:ℕ)).trans cert
  have wp := sum_le_width (by linarith : 0≤ρ) one (c-1)
  have gm := sum_monotone_ratio (by norm_num : (0:ℚ)≤10/11) lo (c+1)
  exact (mul_le_mul_of_nonneg_left wp (by norm_num)).trans (cert.trans
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) lo _) (by linarith) nonneg (pow_nonneg (by linarith) _)))

/-- The normalized inequalities used in N1 and N2. σ is 1−ρ, and the threshold
kσ = 6 chooses the two original estimates for the petal tail. -/
theorem normalized_defect_margins {k c : ℕ} (hk : 1000≤k) (c₀ : 2≤c) (c₁ : c≤15)
    {ρ : ℚ} (low : 10/11≤ρ) (one : ρ<1) :
    let σ := 1-ρ
    let G := geometricSum ρ
    let K := k-15
    let cost := if 6≤k*σ then (G c)^2/σ else (c:ℚ)^2*k
    (1-13/(k:ℚ))*G (c-1)*(G K)^2 ≥ cost+defectCoefficient c*ρ^(c-1)*(G k)^2 := by
  let σ := 1-ρ; let G := geometricSum ρ; let K := k-15; let β := defectCoefficient c
  have rp : 0<ρ := by linarith
  have sp : 0<σ := sub_pos.mpr one
  have kp : (1000:ℚ)≤k := by exact_mod_cast hk
  have kpos : (0:ℚ)<k := by linarith
  have beta : 0≤β := by dsimp [β,defectCoefficient]; split <;> norm_num
  have eps : 987/1000≤1-13/(k:ℚ) := by
    have h : (13:ℚ)/k≤13/1000 := (div_le_iff₀ kpos).mpr (by linarith)
    linarith
  have g (i : ℕ) : 0≤G i := sum_nonneg (fun _ _ => pow_nonneg rp.le _)
  have id (i : ℕ) : G i*σ=1-ρ^i := geom_sum_mul_neg ρ i
  have upper : G k*σ≤1 := by rw [id]; linarith [pow_nonneg rp.le k]
  have x := pow_nonneg rp.le (c-1)
  by_cases high : 6≤k*σ
  · change (if 6≤k*σ then (G c)^2/σ else (c:ℚ)^2*k)+β*ρ^(c-1)*(G k)^2 ≤ (1-13/(k:ℚ))*G (c-1)*(G K)^2
    simp only [high,ite_true]
    have mass := high_mass rp one hk high; change 9945/10000<(σ*G K)^2 at mass
    have cert := dense_defect_polynomial low one.le c₀ c₁
    change 37/2000*G (c-1) ≤ ρ^(c-1)*(G (c+1)-2-β) at cert
    have m := mul_le_mul_of_nonneg_right cert sp.le
    have ec := id (c-1); have ev := id (c+1); have q := id c
    have rc : ρ^c=ρ*ρ^(c-1) := by
      calc _ = ρ^(c-1+1) := congrArg (ρ^·) (by omega)
           _ = _ := by rw [pow_succ,mul_comm]
    have rs : ρ^(c+1)=ρ^2*ρ^(c-1) := by rw [pow_succ,rc]; ring
    have budget : (G c*σ)^2 + β*ρ^(c-1)*σ ≤ (1-37/2000)*(G (c-1)*σ) := by
      rw [q,rc,ec]
      rw [show (ρ^(c-1)*(G (c+1)-2-β))*σ=ρ^(c-1)*(G (c+1)*σ-2*σ-β*σ) by ring,ev,rs] at m
      rw [show (37/2000*G (c-1))*σ=37/2000*(G (c-1)*σ) by ring,ec] at m
      dsimp [σ] at m ⊢; linarith only [m]
    have sq := pow_le_pow_left₀ (mul_nonneg (g k) sp.le) upper 2
    have used := mul_le_mul_of_nonneg_left sq (mul_nonneg (mul_nonneg beta x) sp.le)
    have cost := mul_le_mul eps mass.le (by norm_num) (by linarith)
    have target := mul_le_mul_of_nonneg_right cost (mul_nonneg (g (c-1)) sp.le)
    apply le_of_mul_le_mul_right (a := σ^3) _ (pow_pos sp _)
    rw [add_mul,show (G c)^2/σ*σ^3=(G c*σ)^2 by field_simp]
    linarith only [budget,used,target, mul_nonneg (g (c-1)) sp.le]
  · change (if 6≤k*σ then (G c)^2/σ else (c:ℚ)^2*k)+β*ρ^(c-1)*(G k)^2 ≤ (1-13/(k:ℚ))*G (c-1)*(G K)^2
    simp only [high,ite_false]
    have lowσ : σ<6/1000 := by
      by_contra! h; have := mul_le_mul kp h (by norm_num) kpos.le; linarith
    have r : 994/1000≤ρ := by dsimp [σ] at lowσ; linarith
    have gm := sum_monotone_ratio (by norm_num : (0:ℚ)≤994/1000) r (c-1)
    have base : (961/1000:ℚ)*(c-1:ℕ)≤geometricSum (994/1000) (c-1) := by
      interval_cases c <;> norm_num [geometricSum,sum_range_succ]
    have pref := geometric_prefix_average rp.le one.le (Nat.sub_le k 15)
    change ((k-15:ℕ):ℚ)*G k ≤ k*G K at pref
    have bound : 985/1000*G k ≤ G K := by
      have m : (985/1000:ℚ)*k ≤ (k-15:ℕ) := by rw [Nat.cast_sub (by omega : 15≤k)]; push_cast; linarith
      have z := mul_le_mul_of_nonneg_right m (g k)
      apply le_of_mul_le_mul_left (a := (k:ℚ)) _ kpos
      linarith only [z,pref]
    have sd := pow_le_pow_left₀ ((mul_nonneg (by norm_num) (g k)) : 0≤985/1000*G k) bound 2
    have m := mul_le_mul (mul_le_mul eps (base.trans gm) (by positivity) (by linarith)) sd (sq_nonneg _) (mul_nonneg (by linarith only [eps]) (g _))
    have kg := geometric_at_six rp one (by omega : 0<k) (lt_of_not_ge high)
    change 166/1000*(k:ℚ)<G k at kg
    have square := pow_le_pow_left₀ (by positivity : 0≤166/1000*(k:ℚ)) kg.le 2
    have coeff : (c:ℚ)^2 ≤ (275/10)*((92/100)*(c-1:ℕ)-β) := by
      dsimp [β]; interval_cases c <;> norm_num [defectCoefficient]
    have delta : 0≤(92/100)*(c-1:ℕ)-β := by linarith only [coeff,sq_nonneg (c:ℚ)]
    have factor : 275/10*(k:ℚ) ≤ (G k)^2 := by
      have m := mul_le_mul_of_nonneg_right kp kpos.le; nlinarith only [m,square]
    have count := mul_le_mul_of_nonneg_right coeff kpos.le
    have diff := mul_le_mul_of_nonneg_left factor delta
    have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_one₀ rp.le one.le (n := c-1)) beta) (sq_nonneg (G k))
    have rem := mul_nonneg (Nat.cast_nonneg (c-1) : (0:ℚ)≤(c-1:ℕ)) (sq_nonneg (G k))
    linarith only [m,count,diff,b,rem]

end Tau4Covering
