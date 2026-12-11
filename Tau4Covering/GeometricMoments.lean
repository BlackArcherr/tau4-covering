module

public import Tau4Covering.BinomialEnvelope
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unnormalized moments of the truncated product-geometric distribution -/

@[expose] public section

namespace Tau4Covering
open Finset

/-- Sum over zero-based coordinates, passing their sum to f. -/
def sumBox : List ℕ → (ℕ → ℚ) → ℚ
  | [],f => f 0
  | w::ws,f => ∑ i ∈ range w, sumBox ws (fun j => f (i+j))

theorem sumBox_congr (ws : List ℕ) {f g : ℕ → ℚ} (h : ∀ i, i ≤ ws.sum → f i=g i) :
    sumBox ws f=sumBox ws g := by
  induction ws generalizing f g with
  | nil => exact h 0 (by simp)
  | cons w ws ih =>
    apply sum_congr rfl
    intro i hi; apply ih
    intro j hj; apply h; simp only [List.sum_cons]; have := mem_range.mp hi; omega

theorem sumBox_mono (ws : List ℕ) {f g : ℕ → ℚ} (h : ∀ i, i ≤ ws.sum → f i≤g i) :
    sumBox ws f≤sumBox ws g := by
  induction ws generalizing f g with
  | nil => exact h 0 (by simp)
  | cons w ws ih =>
    apply sum_le_sum; intro i hi; apply ih
    intro j hj; apply h; simp only [List.sum_cons]; have := mem_range.mp hi; omega

theorem sumBox_nonneg (ws : List ℕ) {f : ℕ → ℚ} (h : ∀ i, 0≤f i) : 0≤sumBox ws f := by
  induction ws generalizing f with
  | nil => exact h 0
  | cons w ws ih => exact sum_nonneg (fun i _ => ih (fun j => h (i+j)))

theorem sumBox_add (ws : List ℕ) (f g : ℕ → ℚ) :
    sumBox ws (fun i => f i+g i)=sumBox ws f+sumBox ws g := by
  induction ws generalizing f g with
  | nil => rfl
  | cons w ws ih =>
    simp only [sumBox]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    exact ih (fun j => f (i+j)) (fun j => g (i+j))

theorem sumBox_scale (ws : List ℕ) (a : ℚ) (f : ℕ → ℚ) :
    sumBox ws (fun i => a*f i)=a*sumBox ws f := by
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    simp only [sumBox]; rw [mul_sum]
    exact sum_congr rfl (fun i _ => ih (fun j => f (i+j)))

def mass (ρ : ℚ) (ws : List ℕ) := sumBox ws (fun j => ρ^j)
def firstMoment (ρ : ℚ) (ws : List ℕ) := sumBox ws (fun j => ρ^j*(j:ℚ))
def secondMoment (ρ : ℚ) (ws : List ℕ) := sumBox ws (fun j => ρ^j*(j:ℚ)^2)
def geometricSum (ρ : ℚ) (w : ℕ) := ∑ j ∈ range w, ρ^j

theorem weighted_quadratic (ws : List ℕ) (ρ a b c : ℚ) :
    sumBox ws (fun j => ρ^j*(a+b*j+c*(j:ℚ)^2)) =
      a*mass ρ ws+b*firstMoment ρ ws+c*secondMoment ρ ws := by
  unfold mass firstMoment secondMoment
  rw [← sumBox_scale,← sumBox_scale,← sumBox_scale,← sumBox_add,← sumBox_add]
  apply sumBox_congr; intro _ _; ring

private theorem raw_moments (ρ : ℚ) (w : ℕ) :
    (1-ρ)*firstMoment ρ [w]+w*ρ^w=ρ*mass ρ [w] ∧
    (1-ρ)*secondMoment ρ [w]+(w:ℚ)^2*ρ^w=ρ*(2*firstMoment ρ [w]+mass ρ [w]) := by
  unfold mass firstMoment secondMoment
  simp only [sumBox,Nat.add_zero]
  induction w with
  | zero => simp
  | succ w ih =>
    simp only [sum_range_succ,Nat.cast_succ,pow_succ ρ w]
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

private theorem prepend_moments (ρ : ℚ) (w : ℕ) (ws : List ℕ) :
    mass ρ (w::ws)=mass ρ [w]*mass ρ ws ∧
    firstMoment ρ (w::ws)=firstMoment ρ [w]*mass ρ ws+mass ρ [w]*firstMoment ρ ws ∧
    secondMoment ρ (w::ws)=secondMoment ρ [w]*mass ρ ws+
      2*firstMoment ρ [w]*firstMoment ρ ws+mass ρ [w]*secondMoment ρ ws := by
  have move (i : ℕ) (a b c : ℚ) :
      sumBox ws (fun j => ρ^(i+j)*(a+b*((i+j:ℕ):ℚ)+c*((i+j:ℕ):ℚ)^2)) =
      (ρ^i*(a+b*i+c*(i:ℚ)^2))*mass ρ ws+
      (ρ^i*(b+2*c*i))*firstMoment ρ ws+(ρ^i*c)*secondMoment ρ ws := by
    rw [← weighted_quadratic]; apply sumBox_congr; intro j _
    rw [pow_add,Nat.cast_add]; ring
  have row₀ (i : ℕ) := move i 1 0 0
  have row₁ (i : ℕ) := move i 0 1 0
  have row₂ (i : ℕ) := move i 0 0 1
  simp only [zero_mul,one_mul,mul_zero,mul_one,zero_add,add_zero] at row₀ row₁ row₂
  have h₀ := sum_congr (s₁ := range w) rfl (fun i _ => row₀ i)
  have h₁ := sum_congr (s₁ := range w) rfl (fun i _ => row₁ i)
  have h₂ := sum_congr (s₁ := range w) rfl (fun i _ => row₂ i)
  simp only [sum_add_distrib,← sum_mul] at h₀ h₁ h₂
  constructor
  · simpa only [mass,sumBox,Nat.add_zero] using h₀
  constructor
  · simpa only [firstMoment,mass,sumBox,Nat.add_zero] using h₁
  · have eq : (∑ i ∈ range w, ρ^i*(2*(i:ℚ))) = 2*(∑ i ∈ range w, ρ^i*(i:ℚ)) := by
      rw [mul_sum]; exact sum_congr rfl (fun _ _ => by ring)
    rw [eq] at h₂
    simpa only [secondMoment,firstMoment,mass,sumBox,Nat.add_zero] using h₂

theorem mass_factor (ρ : ℚ) (ws : List ℕ) :
    mass ρ ws=(ws.map (geometricSum ρ)).prod := by
  induction ws with
  | nil => simp [mass,sumBox]
  | cons w ws ih =>
    rw [(prepend_moments ρ w ws).1,ih,List.map_cons,List.prod_cons]
    simp [mass,sumBox,geometricSum]

/-- Moment inequalities after multiplication by the normalizing mass. -/
theorem geometric_moments {ρ : ℚ} (positive : 0≤ρ) (less : ρ<1) (ws : List ℕ) :
    (1-ρ)*firstMoment ρ ws ≤ ws.length*mass ρ ws ∧
    (1-ρ)^2*secondMoment ρ ws ≤ (ws.length:ℚ)*(ws.length+1)*mass ρ ws := by
  let σ := 1-ρ
  have spos : 0≤σ := sub_nonneg.mpr less.le
  have m₀ (s : List ℕ) : 0≤mass ρ s := sumBox_nonneg s (fun j => pow_nonneg positive j)
  have m₁ (s : List ℕ) : 0≤firstMoment ρ s := sumBox_nonneg s (fun j => mul_nonneg (pow_nonneg positive j) (Nat.cast_nonneg _))
  have one (w : ℕ) : σ*firstMoment ρ [w] ≤ mass ρ [w] ∧ σ^2*secondMoment ρ [w] ≤ 2*mass ρ [w] := by
    obtain ⟨a,b⟩ := raw_moments ρ w
    have non := mul_nonneg (Nat.cast_nonneg (α := ℚ) w) (pow_nonneg positive w)
    have non' := mul_nonneg (sq_nonneg (w:ℚ)) (pow_nonneg positive w)
    have rm := mul_le_mul_of_nonneg_right less.le (m₀ [w])
    have low : σ*firstMoment ρ [w] ≤ ρ*mass ρ [w] := by dsimp [σ]; linarith
    have high : σ*secondMoment ρ [w] ≤ ρ*(2*firstMoment ρ [w]+mass ρ [w]) := by dsimp [σ]; linarith
    have h := mul_le_mul_of_nonneg_left high spos
    have i := mul_le_mul_of_nonneg_left low positive
    have bound := mul_le_mul_of_nonneg_right (pow_le_one₀ positive less.le (n := 2)) (m₀ [w])
    refine ⟨low.trans (by linarith),?_⟩
    dsimp [σ] at h i ⊢
    linarith
  induction ws with
  | nil => simp [mass,firstMoment,secondMoment,sumBox]
  | cons w ws ih =>
    obtain ⟨a,b⟩ := one w
    obtain ⟨m,f,s⟩ := prepend_moments ρ w ws
    change σ*firstMoment ρ ws ≤ _ ∧ σ^2*secondMoment ρ ws ≤ _ at ih
    have l : (0:ℚ)≤ws.length := Nat.cast_nonneg _
    have am := mul_le_mul_of_nonneg_right a (m₀ ws)
    have bm := mul_le_mul_of_nonneg_right b (m₀ ws)
    have fi := mul_le_mul_of_nonneg_left ih.1 (m₀ [w])
    have si := mul_le_mul_of_nonneg_left ih.2 (m₀ [w])
    have cross := mul_le_mul a ih.1 (mul_nonneg spos (m₁ ws)) (m₀ [w])
    change σ*firstMoment ρ (w::ws) ≤ _ ∧ σ^2*secondMoment ρ (w::ws) ≤ _
    rw [m,f,s,List.length_cons,Nat.cast_succ]
    constructor <;> linarith

end Tau4Covering
