module

public import Tau4Covering.Critical
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The branching bounds used in the small-core argument (Appendix A) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Members of a candidate family extending the prescribed set. -/
def extensions (F : Family α) (D : Finset α) : Family α := F.filter (D ⊆ ·)

@[simp] theorem mem_extensions {F : Family α} {D A : Finset α} :
    A ∈ extensions F D ↔ A ∈ F ∧ D ⊆ A := by simp [extensions]

/-- If every remaining candidate hits a branching edge, the next level of the
tree covers all candidates. Overlaps can only decrease the number of candidates. -/
theorem extensions_le_branches (F : Family α) (D E : Finset α)
    (hh : ∀ P ∈ extensions F D, ∃ x ∈ E, x ∈ P) (bound : ℕ)
    (hbound : ∀ x ∈ E, (extensions F (insert x D)).card ≤ bound) :
    (extensions F D).card ≤ E.card * bound := by
  have hsub : extensions F D ⊆ E.biUnion (fun x => extensions F (insert x D)) := by
    intro P hP
    obtain ⟨x, hx, hp⟩ := hh P hP
    obtain ⟨hF, hD⟩ := mem_extensions.mp hP
    exact mem_biUnion.mpr ⟨x, hx, mem_extensions.mpr ⟨hF, insert_subset hp hD⟩⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  exact h.trans ((Finset.sum_le_sum hbound).trans_eq (sum_const_nat (fun _ _ => rfl)))

/-- Minimality by inclusion; minimal covers may have different cardinalities. -/
def MinimalCover (G : Family α) (T : Finset α) : Prop :=
  Covers G T ∧ ∀ D ⊂ T, ¬ Covers G D

/-- Lemma A.1. A family of edges of size at most m has at most m^s
inclusion-minimal covers of size s on a finite ground set. -/
theorem minimal_cover_count (V : Finset α) (G : Family α) (s m : ℕ)
    (hsize : ∀ E ∈ G, E.card ≤ m) :
    ((V.powersetCard s).filter (MinimalCover G)).card ≤ m^s := by
  classical
  let F := (V.powersetCard s).filter (MinimalCover G)
  have size {P} (hp : P ∈ F) : P.card = s := (mem_powersetCard.mp (mem_filter.mp hp).1).2
  have minimal {P} (hp : P ∈ F) : MinimalCover G P := (mem_filter.mp hp).2
  have levels (l : ℕ) (D : Finset α) (hl : D.card + l = s) :
      (extensions F D).card ≤ m^l := by
    induction l generalizing D with
    | zero =>
      have h : extensions F D ⊆ {D} := by
        intro P hp
        obtain ⟨hP, hs⟩ := mem_extensions.mp hp
        exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by have := size hP; omega)).symm
      simpa using card_le_card h
    | succ l ih =>
      by_cases cover : Covers G D
      · have he : extensions F D = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro P hp
          obtain ⟨hF, hs⟩ := mem_extensions.mp hp
          have hneq : D ≠ P := fun e => by have := size hF; have := congrArg Finset.card e; omega
          exact (minimal hF).2 D (ssubset_of_subset_of_ne hs hneq) cover
        simp [he]
      · unfold Covers at cover
        push Not at cover
        obtain ⟨E, hE, hdis⟩ := cover
        have hbr := extensions_le_branches F D E (fun P hp => by
          obtain ⟨x, hP, hx⟩ := (minimal (mem_extensions.mp hp).1).1 E hE
          exact ⟨x, hx, hP⟩) (m^l) (fun x hx => ih (insert x D) (by
            rw [card_insert_of_notMem (fun hd => hdis _ hd hx)]; omega))
        rw [pow_succ, Nat.mul_comm]
        exact hbr.trans (Nat.mul_le_mul_right _ (hsize E hE))
  simpa [extensions, F] using levels s ∅ (by simp)

/-- The general branching inequality behind A.2. At depth t, count the
uniform supersets directly with a binomial coefficient. -/
theorem uniform_extensions_bound (V : Finset α) (F : Family α) {k t m : ℕ}
    (hs : (F : Set (Finset α)).Sized k) (hV : ∀ E ∈ F, E ⊆ V)
    (hi : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F t)
    (htk : t ≤ k) (hk : k ≤ m) (D : Finset α) (hD : D.card ≤ t) :
    (extensions F D).card ≤ m^(t-D.card) * (V.card-t).choose (k-t) := by
  have levels (l : ℕ) (D : Finset α) (hl : D.card+l = t) :
      (extensions F D).card ≤ m^l * (V.card-t).choose (k-t) := by
    induction l generalizing D with
    | zero =>
      simp only [Nat.add_zero] at hl
      by_cases hdV : D ⊆ V
      · have hsub : extensions F D ⊆ (V.powersetCard k).filter (D ⊆ ·) := by
          intro P hp
          obtain ⟨hP, hd⟩ := mem_extensions.mp hp
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hV P hP, hs hP⟩, hd⟩
        have h := card_le_card hsub
        simpa [card_filter_powersetCard_subset D V k hdV (hl.trans_le htk), hl] using h
      · have h : extensions F D = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro P hp
          obtain ⟨hP, hsub⟩ := mem_extensions.mp hp
          exact hdV (hsub.trans (hV P hP))
        simp [h]
    | succ l ih =>
      have hnc : ¬ Covers F D := fun h => by have := ht D h; omega
      unfold Covers at hnc
      push Not at hnc
      obtain ⟨E, hE, hdis⟩ := hnc
      have hbr := extensions_le_branches F D E (fun P hp =>
        not_disjoint_iff.mp (hi hE (mem_extensions.mp hp).1)) _ (fun x hx =>
          ih (insert x D) (by rw [card_insert_of_notMem (fun hd => hdis _ hd hx)]; omega))
      calc
        _ ≤ _ := hbr
        _ ≤ m*(m^l * _) := Nat.mul_le_mul_right _ ((hs hE).le.trans hk)
        _ = _ := by rw [pow_succ]; ac_rfl
  exact levels (t-D.card) D (by omega)

end Tau4Covering
