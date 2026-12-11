module

public import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Exact positivity certificates for shifted binomial polynomials

At a left endpoint a, the i-th forward difference of (x+d choose r) is
(a+d choose r−i), or zero when i>r. On a bounded interval [a,a+h] the
checker tests the running sums of these coefficients times (h choose i).
Their nonnegativity implies nonnegativity at every integer in the interval.
For an unbounded interval it suffices to check the coefficients themselves. -/

@[expose] public section

namespace Tau4Covering.Newton
open Finset
open Finset.Nat

structure Term where
  coefficient : ℤ
  offset : ℕ
  degree : ℕ
  deriving DecidableEq, Repr, Inhabited

abbrev Poly := List Term

def eval (p : Poly) (x : ℕ) : ℤ := (p.map (fun t => t.coefficient*((x+t.offset).choose t.degree : ℤ))).sum

def difference (p : Poly) (a i : ℕ) : ℤ :=
  (p.map (fun t => if i≤t.degree then t.coefficient*((a+t.offset).choose (t.degree-i) : ℤ) else 0)).sum

def prefixSum (f : ℕ → ℤ) (h j : ℕ) : ℤ := ∑ i ∈ range j, f i*(h.choose i : ℤ)

private theorem partial_succ (f : ℕ → ℤ) (h j : ℕ) :
    prefixSum f h (j+1)=prefixSum f h j+f j*h.choose j := sum_range_succ ..

theorem expand (p : Poly) {d : ℕ} (rank : ∀ t ∈ p, t.degree≤d) (a s : ℕ) :
    eval p (a+s)=prefixSum (difference p a) s (d+1) := by
  induction p with
  | nil => simp [eval,prefixSum,difference]
  | cons t p ih =>
    have td := rank t (by simp)
    have rest := ih (fun u h => rank u (List.mem_cons_of_mem _ h))
    have van := Nat.add_choose_eq s (a+t.offset) t.degree
    rw [sum_antidiagonal_eq_sum_range_succ_mk,show s+(a+t.offset)=a+s+t.offset by omega] at van
    have single : (∑ i ∈ range (d+1), (if i≤t.degree then t.coefficient*((a+t.offset).choose (t.degree-i) : ℤ) else 0)*(s.choose i : ℤ)) =
        t.coefficient*((a+s+t.offset).choose t.degree : ℤ) := by
      rw [← sum_subset (range_mono (show t.degree+1≤d+1 by omega)) (fun i _ h => by
        have h' : ¬ i ≤ t.degree := by have := mt mem_range.mpr h; omega
        simp [h'])]
      rw [van,Nat.cast_sum,mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [show i≤t.degree by have := mem_range.mp hi; omega,ite_true,Nat.cast_mul]
      ring
    simp only [eval,List.map_cons,List.sum_cons] at rest ⊢
    change _ = ∑ i ∈ range (d+1), ((if i≤t.degree then _ else 0)+difference p a i)*(s.choose i : ℤ)
    simp_rw [add_mul]; rw [sum_add_distrib,single,rest]; rfl

private theorem next_weight (n i : ℕ) :
    ((n:ℤ)+1)*(n.choose i : ℤ)=((n:ℤ)+1-i)*((n+1).choose i : ℤ) := by
  by_cases h : i≤n+1
  · have eq := Nat.choose_mul_succ_eq n i
    rw [Nat.mul_comm,Nat.mul_comm ((n+1).choose i)] at eq
    rw [show (n:ℤ)+1-i=(n+1-i:ℕ) by rw [Nat.cast_sub h,Nat.cast_succ]]
    exact_mod_cast eq
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<i),Nat.choose_eq_zero_of_lt (by omega : n+1<i)]
    simp

private theorem smaller_prefixes (f : ℕ → ℤ) (n D : ℕ)
    (all : ∀ j, j≤D → 0≤prefixSum f (n+1) j) : ∀ j, j≤D → 0≤prefixSum f n j := by
  have invariant (j : ℕ) (small : j≤D) :
      ((n:ℤ)+2-j)*prefixSum f (n+1) j ≤ ((n:ℤ)+1)*prefixSum f n j := by
    induction j with
    | zero => simp [prefixSum]
    | succ j ih =>
      have prev := ih (by omega)
      have good := all j (by omega)
      rw [partial_succ,partial_succ,Nat.cast_succ]
      have eq := congrArg (fun z : ℤ => f j*z) (next_weight n j)
      change f j*(_*_) = f j*(_*_) at eq
      linarith only [prev,good,eq]
  intro j small
  let m := min j (n+1)
  have mD : m≤D := (min_le_left ..).trans small
  have pos : (0:ℤ) < (n:ℤ)+1 := by omega
  have weight : (0:ℤ) ≤ n+2-(m:ℤ) := by dsimp [m]; omega
  have atM : 0 ≤ prefixSum f n m := nonneg_of_mul_nonneg_right
    ((mul_nonneg weight (all m mD)).trans (invariant m mD)) pos
  have eq : prefixSum f n m=prefixSum f n j := sum_subset (range_mono (min_le_left ..)) (by
    intro i hi no
    have h₁ := mem_range.mp hi
    have h₂ := mt mem_range.mpr no
    rw [Nat.choose_eq_zero_of_lt (by dsimp [m] at h₂; omega : n<i)]
    simp)
  rwa [← eq]

theorem finite_positive (p : Poly) (d a h : ℕ) (rank : ∀ t ∈ p, t.degree≤d)
    (ok : ∀ j, j≤d+1 → 0≤prefixSum (difference p a) h j) :
    ∀ x, a≤x → x≤a+h → 0≤eval p x := by
  intro x lo hi
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lo
  have sh : s≤h := by omega
  rw [expand p rank a s]
  suffices ∀ j, j≤d+1 → 0≤prefixSum (difference p a) s j from this _ le_rfl
  clear hi
  induction h, sh using Nat.le_induction with
  | base => exact ok
  | succ h sh ih =>
    exact ih (smaller_prefixes _ h _ ok)

theorem tail_positive (p : Poly) (d a : ℕ) (rank : ∀ t ∈ p, t.degree≤d)
    (ok : ∀ i, i≤d → 0≤difference p a i) :
    ∀ x, a≤x → 0≤eval p x := by
  intro x lo; obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [expand p rank a s]
  exact sum_nonneg (fun i h => mul_nonneg (ok i (by have := mem_range.mp h; omega)) (Int.natCast_nonneg _))

end Tau4Covering.Newton
