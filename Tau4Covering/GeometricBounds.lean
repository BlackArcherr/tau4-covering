module

public import Tau4Covering.GeometricMoments
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The three geometric-series inequalities following Lemma 7.1 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped BigOperators

/-- The average of the first x terms dominates the average of the first y. -/
theorem geometric_prefix_average {ρ : ℚ} (p : 0≤ρ) (less : ρ≤1) {x y : ℕ} (xy : x≤y) :
    (x:ℚ)*geometricSum ρ y ≤ (y:ℚ)*geometricSum ρ x := by
  induction y, xy using Nat.le_induction with
  | base => rfl
  | succ y xy ih =>
    have each := sum_le_sum (s := range x) (g := fun j => ρ^j)
      (fun i hi => pow_le_pow_of_le_one p less ((mem_range.mp hi).le.trans xy))
    simp only [sum_const,card_range,nsmul_eq_mul] at each
    change (x:ℚ)*ρ^y ≤ geometricSum ρ x at each
    change _ ≤ _ at ih
    simp only [geometricSum,sum_range_succ,Nat.cast_succ,mul_add,add_mul,one_mul] at ih each ⊢
    exact add_le_add ih each

theorem geometric_increments {ρ : ℚ} (p : 0<ρ) (less : ρ≤1) :
    geometricSum ρ 0=0 ∧ StrictMono (geometricSum ρ) ∧
    ∀ x : ℕ, geometricSum ρ (x+2)-geometricSum ρ (x+1) ≤ geometricSum ρ (x+1)-geometricSum ρ x := by
  refine ⟨by simp [geometricSum],strictMono_nat_of_lt_succ (fun x => ?_),fun x => ?_⟩
  · simp [geometricSum,sum_range_succ,pow_pos p]
  · have h := pow_le_pow_of_le_one p.le less (Nat.le_succ x)
    simp only [geometricSum,sum_range_succ,add_sub_cancel_left]
    exact h

/-- The real geometric sum agrees with the rational sum at rational ratios. -/
def realGeom (ρ : ℝ) (x : ℕ) := ∑ i ∈ range x, ρ^i

theorem realGeom_rat (ρ : ℚ) (x : ℕ) : realGeom (ρ:ℝ) x=(geometricSum ρ x : ℝ) := by
  simp [realGeom,geometricSum]

/-- G2. Pairing exponents that sum to x−1 gives the geometric-mean bound. -/
theorem geometric_mean_bound {ρ : ℝ} (p : 0<ρ) (x : ℕ) :
    (x:ℝ)*ρ^(((x:ℝ)-1)/2) ≤ realGeom ρ x := by
  have pair (i : ℕ) (h : i ∈ range x) :
      2*ρ^(((x:ℝ)-1)/2) ≤ ρ^i+ρ^(x-1-i) := by
    have cap : i < x := mem_range.mp h
    let a := ρ^((i:ℝ)/2); let b := ρ^(((x-1-i:ℕ):ℝ)/2)
    have aa : a*a=ρ^i := by
      rw [show a*a=ρ^((i:ℝ)/2+(i:ℝ)/2) by rw [Real.rpow_add p]]; rw [show (i:ℝ)/2+i/2=i by ring,Real.rpow_natCast]
    have bb : b*b=ρ^(x-1-i) := by
      dsimp [b]; rw [← Real.rpow_add p,show (((x-1-i:ℕ):ℝ)/2)+((x-1-i:ℕ):ℝ)/2=(x-1-i:ℕ) by ring,Real.rpow_natCast]
    have ab : a*b=ρ^(((x:ℝ)-1)/2) := by
      dsimp [a,b]; rw [← Real.rpow_add p,Nat.cast_sub (by omega : i≤x-1),Nat.cast_sub (by omega : 1≤x),Nat.cast_one]; congr 1; ring
    nlinarith only [sq_nonneg (a-b),aa,bb,ab]
  have h := sum_le_sum (s := range x) pair
  rw [sum_add_distrib,sum_range_reflect (fun i => ρ^i),sum_const,card_range,nsmul_eq_mul] at h
  change _ ≤ ∑ i ∈ range x, ρ^i
  linarith

/-- G3, including the exponential envelope and the uniform decimal bound. -/
theorem geometric_exponential_bounds {ρ : ℝ} (p : 0<ρ) (less : ρ<1) (x : ℕ) :
    let σ := 1-ρ
    (1-Real.exp (-σ*x))/σ ≤ realGeom ρ x ∧ realGeom ρ x ≤ min (x:ℝ) (1/σ) ∧
    (1-Real.exp (-1))*min (x:ℝ) (1/σ) ≤ realGeom ρ x ∧
    (632/1000:ℝ)*min (x:ℝ) (1/σ) ≤ realGeom ρ x := by
  let σ := 1-ρ
  have pos : 0<σ := sub_pos.mpr less
  have eq : realGeom ρ x*σ=1-ρ^x := geom_sum_mul_neg ρ x
  have sp : ρ ≤ Real.exp (-σ) := by
    have h := Real.add_one_le_exp (-σ); dsimp [σ] at h; linarith
  have raised := pow_le_pow_left₀ p.le sp x
  rw [← Real.exp_nat_mul] at raised
  have env : (1-Real.exp (-σ*x))/σ ≤ realGeom ρ x := by
    apply (div_le_iff₀ pos).mpr
    rw [eq,mul_comm (-σ)]; linarith
  have up : realGeom ρ x ≤ min (x:ℝ) (1/σ) := by
    apply le_min
    · have h := sum_le_sum (s := range x) (fun (i : ℕ) (_ : i ∈ range x) => pow_le_one₀ p.le less.le (n := i))
      simpa [realGeom] using h
    · apply (le_div_iff₀ pos).mpr; rw [eq]; linarith [pow_nonneg p.le x]
  have chord (z : ℝ) (z₀ : 0≤z) (z₁ : z≤1) : (1-Real.exp (-1))*min z 1 ≤ 1-Real.exp (-z) := by
    rw [min_eq_left z₁]
    have h : Real.exp ((1-z)*0+z*(-1)) ≤ (1-z)*Real.exp 0+z*Real.exp (-1) :=
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) z₀ (by ring)
    rw [mul_zero,zero_add,mul_neg_one,Real.exp_zero,mul_one] at h
    linarith
  have mp : 0 ≤ min (x:ℝ) (1/σ) := le_min (Nat.cast_nonneg x) (by positivity)
  have lower : (1-Real.exp (-1))*min (x:ℝ) (1/σ) ≤ realGeom ρ x := by
    apply le_trans _ env
    apply (le_div_iff₀ pos).mpr
    by_cases small : (x:ℝ)≤1/σ
    · have z₁ := (le_div_iff₀ pos).mp small
      have h := chord (x*σ) (mul_nonneg (Nat.cast_nonneg _) pos.le) z₁
      rw [min_eq_left z₁] at h
      rw [min_eq_left small]; convert h using 1 <;> ring_nf
    · have large := (div_le_iff₀ pos).mp (le_of_not_ge small)
      have ex := Real.exp_le_exp.mpr (show -σ*(x:ℝ)≤ -1 by linarith)
      rw [min_eq_right (le_of_not_ge small),mul_assoc,div_mul_cancel₀ _ pos.ne']
      linarith
  have decimal : (632/1000:ℝ) ≤ 1-Real.exp (-1) := by linarith [Real.exp_neg_one_lt_d9]
  exact ⟨env,up,lower,(mul_le_mul_of_nonneg_right decimal mp).trans lower⟩

theorem geometric_eleven {ρ : ℝ} (low : 10/11<ρ) (less : ρ<1) {x : ℕ} (hx : 11≤x) :
    (695/100:ℝ)<realGeom ρ x := by
  obtain ⟨_,_,_,bound⟩ := geometric_exponential_bounds (by linarith : 0<ρ) less x
  have s : 0<1-ρ := by linarith
  have a : (11:ℝ) ≤ x := by exact_mod_cast hx
  have b : (11:ℝ) ≤ 1/(1-ρ) := (le_div_iff₀ s).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left (le_min a b) (by norm_num : (0:ℝ)≤632/1000)
  linarith

end Tau4Covering
