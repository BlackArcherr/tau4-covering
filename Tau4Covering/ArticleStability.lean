module

public import Tau4Covering.Article
import Mathlib.Tactic.Linarith

/-! # Stability and equality, with the same competitor class in both ranges -/

@[expose] public section
namespace Tau4Covering.Article
open Finset
open scoped Classical

variable {n k s : ℕ}

def Outside (k : ℕ) (F : Family (Fin n)) :=
  Admissible k 4 F ∧ ¬∃ H, F ⊆ H ∧ Maximizer k 4 H

theorem outside_iff (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (C : Config (Fin n) k)
    (F : Family (Fin n)) : Outside k F ↔ OffReference C F := by
  have eq := ((main_theorem hk hn).2 C).2
  have same : (∃ H, F ⊆ H ∧ Maximizer k 4 H) ↔ ContainedInCopy F C.family := by
    constructor
    · rintro ⟨H,sub,best⟩
      obtain ⟨σ,rfl⟩ := (eq H).mp best
      exact ⟨σ,sub⟩
    · rintro ⟨σ,sub⟩
      exact ⟨_,sub,(eq _).mpr ⟨σ,rfl⟩⟩
  rw [Outside,admissible_iff,same]
  simp only [HalfAdmissible,OffReference,and_assoc]

/-- Theorem 1.2 in terms of the extremal function. All displayed differences
are rational differences, including the two differences of binomials. -/
theorem stability (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) :
    let b := n-1-k
    let T := ((b-1).choose (k-3):ℚ) - (b-k).choose (k-3)
    let U : ℚ := b.choose (k-1)
    let D₂ := ((b-2).choose (k-3):ℚ) - (b-k-1).choose (k-3)
    let loss := fun F : Family (Fin n) => (c n k 4:ℚ) - F.card
    (∀ F, Outside k F →
      (n ≤ 12*k → 7*U/10000 ≤ loss F) ∧ (12*k ≤ n → T/2 ≤ loss F) ∧ T/1250 ≤ loss F) ∧
    ∃ E, Outside k E ∧ loss E = D₂-1 ∧ D₂-1 < T := by
  obtain ⟨⟨C⟩,main⟩ := main_theorem hk hn
  obtain ⟨h,E,off,e,lt⟩ := sharp_stability hk hn C
  have t := Nat.choose_le_choose (k-3) (show n-1-k-k ≤ n-1-k-1 by omega)
  have d := Nat.choose_le_choose (k-3) (show n-1-k-k-1 ≤ n-1-k-2 by omega)
  dsimp only
  rw [(main C).1]
  constructor
  · intro F out
    obtain ⟨a,b,g⟩ := h F ((outside_iff hk hn C F).mp out)
    refine ⟨?_,?_,?_⟩
    · intro lo
      have l := (Nat.cast_le (α:=ℚ)).mpr (a lo)
      push_cast at l
      linarith only [l]
    · intro hi
      have l := (Nat.cast_le (α:=ℚ)).mpr (b hi)
      rw [Nat.cast_add,Nat.cast_sub t] at l
      push_cast at l
      linarith only [l]
    · have l := (Nat.cast_le (α:=ℚ)).mpr g
      rw [Nat.cast_add,Nat.cast_sub t] at l
      push_cast at l
      linarith only [l]
  · have eq := congrArg (Nat.cast (R:=ℚ)) e
    have l := (Nat.cast_lt (α:=ℚ)).mpr lt
    rw [Nat.cast_add,Nat.cast_sub d] at eq
    rw [Nat.cast_add,Nat.cast_sub t] at l
    push_cast at eq
    exact ⟨E,(outside_iff hk hn C E).mpr off,by linarith only [eq],by linarith only [eq,l]⟩

/-- Theorem 1.3, including the converse for arbitrary six-edge completions
and a collection of actual maximizers, with their ambient isomorphisms excluded. -/
theorem lower_window (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s) :
    c n k 4 + 6*(k+s).choose (k-1) = (n-1).choose (k-1)+6 ∧
    (∀ F : Family (Fin n), Maximizer k 4 F ↔ SixCompletion k F) ∧
    ∃ F : Fin (k/6) → Family (Fin n), (∀ i, Maximizer k 4 (F i)) ∧
      ∀ i j, i ≠ j → ¬ IsCopy (F i) (F j) := by
  obtain ⟨⟨E,sz,i,t,e⟩,bound⟩ := window_extremal hk hn
  have low := card_le_c ((admissible_iff E).mpr (show HalfAdmissible n k 4 E from ⟨sz,i,t⟩))
  have high : c n k 4 ≤ E.card := by
    apply c_le
    intro F ad
    obtain ⟨sF,iF,tF⟩ := (admissible_iff F).mp ad
    have := (bound F sF iF tF).1
    omega
  have eq (F : Family (Fin n)) : Maximizer k 4 F ↔ SixCompletion k F := by
    constructor
    · rintro ⟨ad,size⟩
      obtain ⟨sF,iF,tF⟩ := (admissible_iff F).mp ad
      exact (bound F sF iF tF).2.mp (by omega)
    · intro h
      obtain ⟨sF,iF,tF,cnt⟩ := six_completion_card hk hn h
      exact ⟨(admissible_iff F).mpr ⟨sF,iF,tF⟩,by omega⟩
  obtain ⟨F,hF,ne⟩ := window_many_maximizers hk hn
  exact ⟨by omega,eq,F,fun j => (eq _).mpr (hF j),ne⟩

theorem lower_window_stability (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s) :
    0 < windowDelta k s ∧ ∀ F : Family (Fin n), Outside k F →
      (F.card:ℚ) + windowDelta k s ≤ c n k 4 := by
  obtain ⟨cnt,eq,_⟩ := lower_window hk hn
  have pos := mt (window_margin_iff k s 0).mpr (window_margin_positive hk)
  rw [Nat.cast_zero,not_le] at pos
  refine ⟨pos,?_⟩
  rintro F ⟨ad,no⟩
  obtain ⟨sz,i,t⟩ := (admissible_iff F).mp ad
  have b := (window_stability_exact hk hn F sz i t (by
    rintro ⟨H,sub,h⟩
    exact no ⟨H,sub,(eq H).mpr h⟩)).2
  have q := congrArg (Nat.cast (R:=ℚ)) cnt
  push_cast at q
  linarith only [q,b]

theorem lower_window_example (hk : 13 ≤ k) (hn : n=2*k+1) :
    ∃ F : Family (Fin n), Outside k F ∧ F.card+(k-2)=c n k 4 := by
  obtain ⟨cnt,eq,_⟩ := lower_window (s:=0) hk hn
  simp only [Nat.add_zero,hn,Nat.add_sub_cancel] at cnt
  rw [Nat.choose_symm_of_eq_add (b:=1) (show k=k-1+1 by omega),Nat.choose_one_right] at cnt
  obtain ⟨F,sz,i,t,no,cntF⟩ := window_seven_example hk hn
  refine ⟨F,⟨(admissible_iff F).mpr ⟨sz,i,t⟩,?_⟩,?_⟩
  · rintro ⟨H,sub,h⟩
    exact no ⟨H,sub,(eq H).mp h⟩
  · rw [← hn] at cnt
    omega

end Tau4Covering.Article
