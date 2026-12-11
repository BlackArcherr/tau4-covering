module

public import Tau4Covering.Branching
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Edge shrinking and the layers of the peeling argument (Appendix A.3) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Every old edge contains at least one of the proposed generators. -/
def GeneratedBy (F H : Family α) : Prop := ∀ A ∈ F, ∃ E ∈ H, E ⊆ A

private theorem covers_edge_of_intersecting {G : Family α} (hi : (G : Set (Finset α)).Intersecting)
    {A : Finset α} (ha : A ∈ G) : Covers G A := by
  intro E he
  obtain ⟨x,hx,he⟩ := not_disjoint_iff.mp (hi ha he)
  exact ⟨x,hx,he⟩

/-- Shrink edges to inclusion-minimal covers while preserving intersection
and containment of generators in the old edges. -/
theorem shrink_to_minimal (G : Family α) (hi : (G : Set (Finset α)).Intersecting) :
    ∃ H : Family α, (H : Set (Finset α)).Intersecting ∧ GeneratedBy G H ∧
      (∀ B ∈ H, ∃ E ∈ G, B ⊆ E) ∧ ∀ B ∈ H, MinimalCover H B := by
  classical
  by_cases done : ∀ B ∈ G, MinimalCover G B
  · exact ⟨G,hi,fun A ha => ⟨A,ha,Subset.rfl⟩,fun A ha => ⟨A,ha,Subset.rfl⟩,done⟩
  · simp only [MinimalCover,not_forall] at done
    obtain ⟨A,ha,hbad⟩ := done
    have hn : ¬ (∀ B ⊂ A, ¬ Covers G B) := fun h =>
      hbad ⟨covers_edge_of_intersecting hi ha,h⟩
    push Not at hn
    obtain ⟨B,hBA,hB⟩ := hn
    let T := insert B (G.erase A)
    have hBn := hB A ha
    have hiT : (T : Set (Finset α)).Intersecting := by
      intro E he D hd
      change E ∈ insert B (G.erase A) at he
      change D ∈ insert B (G.erase A) at hd
      rcases mem_insert.mp he with he | he <;> rcases mem_insert.mp hd with hd | hd
      · subst E; subst D
        obtain ⟨z,hz,_⟩ := hBn
        exact not_disjoint_iff.mpr ⟨z,hz,hz⟩
      · subst E
        obtain ⟨z,hz,hD⟩ := hB _ (mem_erase.mp hd).2
        exact not_disjoint_iff.mpr ⟨z,hz,hD⟩
      · subst D
        obtain ⟨z,hz,hE⟩ := hB _ (mem_erase.mp he).2
        exact not_disjoint_iff.mpr ⟨z,hE,hz⟩
      · exact hi (mem_erase.mp he).2 (mem_erase.mp hd).2
    have weight : (∑ A ∈ T, A.card) < ∑ A ∈ G, A.card := by
      have hh := add_sum_erase G Finset.card ha
      have hl := card_lt_card hBA
      by_cases h : B ∈ G.erase A
      · simp only [T,insert_eq_of_mem h]; omega
      · simp only [T,sum_insert h]; omega
    obtain ⟨H,hI,gen,back,hmin⟩ := shrink_to_minimal T hiT
    refine ⟨H,hI,?_,?_,hmin⟩
    · intro E he
      by_cases h : E=A
      · obtain ⟨D,hd,hDB⟩ := gen B (mem_insert_self ..)
        exact ⟨D,hd,h ▸ hDB.trans hBA.subset⟩
      · exact gen E (mem_insert_of_mem (mem_erase.mpr ⟨h,he⟩))
    · intro E he
      obtain ⟨D,hd,hED⟩ := back E he
      rcases mem_insert.mp hd with rfl | hd
      · exact ⟨A,ha,hED.trans hBA.subset⟩
      · exact ⟨D,(mem_erase.mp hd).2,hED⟩
termination_by ∑ A ∈ G, A.card

/-- One complete rank step in A.3. The lower layer inherits intersection,
the minimum-cover count and rigidity in the presence of a singleton. -/
theorem peel_step (V : Finset α) (G : Family α) (m : ℕ) (hi : (G : Set (Finset α)).Intersecting)
    (hV : ∀ A ∈ G, A ⊆ V) (hr : ∀ A ∈ G, A.card ≤ m) :
    ∃ R W : Family α, GeneratedBy G (R ∪ W) ∧ (R : Set (Finset α)).Intersecting ∧
      (∀ A ∈ R, A ⊆ V ∧ A.card < m) ∧ (∀ A ∈ W, A ⊆ V ∧ A.card=m) ∧
      W.card ≤ m^m ∧ (∀ b, (R.filter (fun A => A.card=b)).card ≤ m^b) ∧
      (∀ x, {x} ∈ R → R={{x}}) := by
  classical
  obtain ⟨H,hI,hgen,back,hmin⟩ := shrink_to_minimal G hi
  let W := H.filter (fun A => A.card=m)
  let R := H.filter (fun A => A.card≠m)
  have sup (A) (ha : A ∈ H) : A ⊆ V ∧ A.card ≤ m := by
    obtain ⟨E,he,hAE⟩ := back A ha
    exact ⟨hAE.trans (hV _ he),(card_le_card hAE).trans (hr _ he)⟩
  have count (b : ℕ) : (H.filter (fun A => A.card=b)).card ≤ m^b := by
    have sub : H.filter (fun A => A.card=b) ⊆ (V.powersetCard b).filter (MinimalCover H) := by
      intro A ha
      obtain ⟨hh,hc⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(sup _ hh).1,hc⟩,hmin A hh⟩
    exact (card_le_card sub).trans (minimal_cover_count V H b m (fun A h => (sup _ h).2))
  refine ⟨R,W,?_,?_,?_,?_,count m,?_,?_⟩
  · have eq : R ∪ W = H := by ext; simp [R,W]; tauto
    rwa [eq]
  · exact fun _ ha _ hb => hI (mem_filter.mp ha).1 (mem_filter.mp hb).1
  · intro A h
    obtain ⟨ha,hn⟩ := mem_filter.mp h
    exact ⟨(sup A ha).1,lt_of_le_of_ne (sup A ha).2 hn⟩
  · intro A h
    obtain ⟨ha,hn⟩ := mem_filter.mp h
    exact ⟨(sup A ha).1,hn⟩
  · intro b
    exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (count b)
  · intro x hx
    apply Finset.Subset.antisymm _ (singleton_subset_iff.mpr hx)
    intro A hA
    have h₁ := (mem_filter.mp hx).1
    have h₂ := (mem_filter.mp hA).1
    obtain ⟨a,ha,hax⟩ := not_disjoint_iff.mp (hI h₂ h₁)
    have hsub : {x} ⊆ A := singleton_subset_iff.mpr ((mem_singleton.mp hax) ▸ ha)
    apply mem_singleton.mpr
    by_contra hn
    exact (hmin A h₂).2 {x} (ssubset_of_subset_of_ne hsub (fun e => hn e.symm)) (hmin {x} h₁).1

end Tau4Covering
