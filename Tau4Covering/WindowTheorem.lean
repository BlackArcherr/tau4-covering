module

public import Tau4Covering.WindowGap

/-! # The extremal theorem at the beginning of 2k<n<3k−2 (Appendix В) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- A full star completed by six intersecting edges away from its centre. -/
def SixCompletion {n : ℕ} (k : ℕ) (H : Family (Fin n)) : Prop :=
  ∃ (x : Fin n) (G : Family (Fin n)), G.card=6 ∧ (∀ A ∈ G, A ⊆ univ.erase x) ∧
    (G : Set (Finset (Fin n))).Sized k ∧ (G : Set (Finset (Fin n))).Intersecting ∧
    CoverAtLeast G 3 ∧ H=star univ x (k-1) G

theorem six_completion_card {n k s : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    {H : Family (Fin n)} (h : SixCompletion k H) :
    (H : Set (Finset (Fin n))).Sized k ∧ (H : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast H 4 ∧
      H.card+6*(k+s).choose (k-1)=(n-1).choose (k-1)+6 := by
  obtain ⟨x,G,six,sub,sz,hi,ht,rfl⟩ := h
  have hv : (univ.erase x).card=2*k+s := by simp [card_erase_of_mem]; omega
  have miss := six_misses_exact (univ.erase x) G hv.le (by omega) sub sz hi ht six
  rw [hv,show 2*k+s-k=k+s by omega] at miss
  obtain ⟨size,inter,cov,count⟩ := six_star x G (by omega) (by omega) six sub sz hi ht
  exact ⟨size,inter,cov,by rwa [miss] at count⟩

private theorem window_classify_or_gap {k s n : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) :
    (∃ H, F ⊆ H ∧ SixCompletion k H) ∨ ∃ g, 0 < g ∧ WindowMargin k s g ∧
      F.card+6*(k+s).choose (k-1)+g ≤ (n-1).choose (k-1)+6 := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨x,_,hmin⟩ := exists_min_image (univ : Finset (Fin n)) (fun y => (away F y).card) ⟨z,mem_univ _⟩
  rcases window_core_cases hk hn F sz hi ht x (fun y => hmin y (mem_univ _)) with six | gap
  · left
    refine ⟨_,subset_star_away (x := x) (V := univ) (r := k-1) (fun _ _ => subset_univ _)
      (by rwa [show k-1+1=k by omega]) hi,x,away F x,six,?_,?_,?_,coverAtLeast_away ht,rfl⟩
    · exact fun A h => subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩
    · exact fun _ h => sz (mem_away.mp h).1
    · exact fun _ h _ h' => hi (mem_away.mp h).1 (mem_away.mp h').1
  · exact Or.inr gap

/-- Theorem В. The exact maximum is attained, and equality characterizes
all six-edge completions, including at the boundary s=0. -/
theorem window_extremal {n k s : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s) :
    (∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧
      (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4 ∧
      F.card+6*(k+s).choose (k-1)=(n-1).choose (k-1)+6) ∧
    ∀ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k →
      (F : Set (Finset (Fin n))).Intersecting → CoverAtLeast F 4 →
      F.card+6*(k+s).choose (k-1) ≤ (n-1).choose (k-1)+6 ∧
        (F.card+6*(k+s).choose (k-1)=(n-1).choose (k-1)+6 ↔ SixCompletion k F) := by
  refine ⟨window_attainment (by omega) (by omega) hn,?_⟩
  intro F sz hi ht
  rcases window_classify_or_gap hk hn F sz hi ht with ⟨H,sub,hH⟩ | ⟨g,pos,_,bound⟩
  · have card := (six_completion_card hk hn hH).2.2.2
    have le := card_le_card sub
    exact ⟨by omega,fun he => (eq_of_subset_of_card_le sub (by omega)) ▸ hH,
      fun h => (six_completion_card hk hn h).2.2.2⟩
  · exact ⟨by omega,fun h => False.elim (by omega),fun h => (six_completion_card hk hn h).2.2.2⟩

/-- Proposition В.5. Every family outside all six-edge completions loses at
least the explicitly stated margin. -/
theorem window_stability {n k s : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (outside : ¬∃ H, F ⊆ H ∧ SixCompletion k H) :
    ∃ g, 0 < g ∧ WindowMargin k s g ∧ F.card+6*(k+s).choose (k-1)+g ≤ (n-1).choose (k-1)+6 :=
  (window_classify_or_gap hk hn F sz hi ht).resolve_left outside

end Tau4Covering
