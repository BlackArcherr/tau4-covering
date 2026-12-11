module

public import Tau4Covering.Basic
public import Mathlib.Data.Finset.Slice

/-! # Completing a core by a star and removing its centre -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Add all sets consisting of the centre and an `r`-cover of the core. -/
noncomputable def star (V : Finset α) (x : α) (r : ℕ) (G : Family α) : Family α :=
  G ∪ (coversOf (V.erase x) r G).image (insert x)

theorem card_star (V : Finset α) (x : α) (r : ℕ) (G : Family α)
    (hx : ∀ A ∈ G, x ∉ A) :
    (star V x r G).card = G.card + (coversOf (V.erase x) r G).card := by
  unfold star
  rw [card_union_of_disjoint, insert_image_card]
  · intro D hD
    exact (subset_erase.mp (mem_coversOf.mp hD).1).2
  · apply disjoint_left.mpr
    intro D hD hi
    obtain ⟨E, _, rfl⟩ := mem_image.mp hi
    exact hx _ hD (mem_insert_self ..)

theorem intersecting_star {V : Finset α} {x : α} {r : ℕ} {G : Family α}
    (hG : (G : Set (Finset α)).Intersecting) :
    (star V x r G : Set (Finset α)).Intersecting := by
  intro A hA B hB
  change A ∈ G ∪ _ at hA
  change B ∈ G ∪ _ at hB
  rcases mem_union.mp hA with ha | ha <;> rcases mem_union.mp hB with hb | hb
  · exact hG ha hb
  · obtain ⟨D, hD, rfl⟩ := mem_image.mp hb
    obtain ⟨a, had, haA⟩ := (mem_coversOf.mp hD).2.2 _ ha
    exact not_disjoint_iff.mpr ⟨a, haA, mem_insert_of_mem had⟩
  · obtain ⟨D, hD, rfl⟩ := mem_image.mp ha
    obtain ⟨a, had, haB⟩ := (mem_coversOf.mp hD).2.2 _ hb
    exact not_disjoint_iff.mpr ⟨a, mem_insert_of_mem had, haB⟩
  · obtain ⟨_, _, rfl⟩ := mem_image.mp ha
    obtain ⟨_, _, rfl⟩ := mem_image.mp hb
    exact not_disjoint_iff.mpr ⟨x, mem_insert_self .., mem_insert_self ..⟩

theorem covers_star {V D : Finset α} {x : α} {r : ℕ} {G : Family α}
    (hD : Covers G D) : Covers (star V x r G) (insert x D) := by
  intro A hA
  rcases mem_union.mp hA with h | h
  · obtain ⟨a, ha, haA⟩ := hD A h
    exact ⟨a, mem_insert_of_mem ha, haA⟩
  · obtain ⟨_, _, rfl⟩ := mem_image.mp h
    exact ⟨x, mem_insert_self .., mem_insert_self ..⟩

theorem sized_star {V : Finset α} {x : α} {r : ℕ} {G : Family α}
    (hG : (G : Set (Finset α)).Sized (r+1)) :
    (star V x r G : Set (Finset α)).Sized (r+1) := by
  intro A hA
  rcases mem_union.mp hA with h | h
  · exact hG h
  · obtain ⟨P, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hs, hc, _⟩ := mem_coversOf.mp hp
    rw [card_insert_of_notMem (subset_erase.mp hs).2, hc]

/-- Fact F0. At most `r` edges suffice to build a disjoint transversal, one
point per edge, and then to extend it to an `r`-set. -/
theorem coverAtLeast_star {V : Finset α} {x : α} {r t : ℕ} {G : Family α}
    (hsub : ∀ A ∈ G, A ⊆ V.erase x)
    (hlarge : ∀ A ∈ G, t < A.card) (hcount : G.card ≤ r)
    (hroom : r + t + 1 ≤ V.card) (ht : CoverAtLeast G t) :
    CoverAtLeast (star V x r G) (t + 1) := by
  classical
  intro D hD
  by_contra! hsmall
  have hcore : Covers G D := fun A hA => hD A (mem_union_left _ hA)
  by_cases hx : x ∈ D
  · have hcov : Covers G (D.erase x) := by
      intro A hA
      obtain ⟨a, ha, haA⟩ := hcore A hA
      exact ⟨a, mem_erase.mpr ⟨(mem_erase.mp (hsub A hA haA)).1, ha⟩, haA⟩
    have := ht _ hcov
    rw [card_erase_of_mem hx] at this
    have := card_pos.mpr ⟨x, hx⟩
    omega
  · let U := (V.erase x) \ D
    have hex (A : {A // A ∈ G}) : ∃ a, a ∈ A.val ∧ a ∈ U := by
      have hh := hlarge A A.property
      obtain ⟨a, ha⟩ := sdiff_nonempty_of_card_lt_card (show D.card < A.val.card by omega)
      obtain ⟨haA, han⟩ := mem_sdiff.mp ha
      exact ⟨a, haA, mem_sdiff.mpr ⟨hsub A A.property haA, han⟩⟩
    choose f hf using hex
    let S := G.attach.image f
    have hSU : S ⊆ U := by
      intro a ha
      obtain ⟨A, _, rfl⟩ := mem_image.mp ha
      exact (hf A).2
    have hSc : S.card ≤ r := (card_image_le.trans (by simpa using hcount))
    have hUc : r ≤ U.card := by
      have h := le_card_sdiff D (V.erase x)
      have := pred_card_le_card_erase (a := x) (s := V)
      change r ≤ ((V.erase x) \ D).card
      omega
    obtain ⟨P, hSP, hPU, hPc⟩ := exists_subsuperset_card_eq hSU hSc hUc
    have hp : P ∈ coversOf (V.erase x) r G := by
      refine mem_coversOf.mpr ⟨hPU.trans sdiff_subset, hPc, ?_⟩
      intro A hA
      let i : {A // A ∈ G} := ⟨A, hA⟩
      exact ⟨f i, hSP (mem_image_of_mem f (mem_attach _ i)), (hf i).1⟩
    obtain ⟨a, ha, hai⟩ := hD (insert x P) (mem_union_right _ (mem_image_of_mem _ hp))
    rcases mem_insert.mp hai with rfl | hap
    · exact hx ha
    · exact (mem_sdiff.mp (hPU hap)).2 ha

/-- An intersecting uniform family is contained in the full star completion of its core. -/
theorem subset_star_away {V : Finset α} {x : α} {r : ℕ} {F : Family α}
    (hsub : ∀ A ∈ F, A ⊆ V) (hsize : (F : Set (Finset α)).Sized (r+1))
    (hF : (F : Set (Finset α)).Intersecting) :
    F ⊆ star V x r (away F x) := by
  intro A hA
  by_cases hx : x ∈ A
  · apply mem_union_right
    refine mem_image.mpr ⟨A.erase x, mem_coversOf.mpr ⟨erase_subset_erase x (hsub A hA), ?_, ?_⟩,
      insert_erase hx⟩
    · rw [card_erase_of_mem hx, hsize hA]; omega
    · intro B hB
      obtain ⟨hb, hnx⟩ := mem_away.mp hB
      obtain ⟨a, haA, haB⟩ := not_disjoint_iff.mp (hF hA hb)
      exact ⟨a, mem_erase.mpr ⟨fun he => hnx (he ▸ haB), haA⟩, haB⟩
  · exact mem_union_left _ (mem_away.mpr ⟨hA, hx⟩)

/-- Fact F1. Deleting the centre embeds its link into the family of
transversals of the core. -/
theorem core_reduction {V : Finset α} {x : α} {r : ℕ} {F : Family α}
    (hsub : ∀ A ∈ F, A ⊆ V) (hsize : (F : Set (Finset α)).Sized (r+1))
    (hF : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F 4) :
    CoverAtLeast (away F x) 3 ∧
      F.card ≤ (away F x).card + (coversOf (V.erase x) r (away F x)).card := by
  refine ⟨coverAtLeast_away ht, ?_⟩
  rw [← card_star _ _ _ _ (fun A hA => (mem_away.mp hA).2)]
  exact card_le_card (subset_star_away hsub hsize hF)

end Tau4Covering
