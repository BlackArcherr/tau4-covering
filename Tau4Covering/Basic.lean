module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Powerset

/-! # Covers of finite set families -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

abbrev Family (α : Type*) := Finset (Finset α)

/-- A cover of a family meets each member. -/
def Covers (F : Family α) (D : Finset α) : Prop :=
  ∀ A ∈ F, ∃ a ∈ D, a ∈ A

/-- Every cover has at least `t` points. This also applies to families with an empty edge. -/
def CoverAtLeast (F : Family α) (t : ℕ) : Prop :=
  ∀ D, Covers F D → t ≤ D.card

/-- The covers of size `r` contained in the ground set `V`. -/
noncomputable def coversOf (V : Finset α) (r : ℕ) (F : Family α) : Family α :=
  (V.powersetCard r).filter (Covers F)

omit [DecidableEq α] in
@[simp] theorem mem_coversOf {V D : Finset α} {r : ℕ} {F : Family α} :
    D ∈ coversOf V r F ↔ D ⊆ V ∧ D.card = r ∧ Covers F D := by
  simp [coversOf, and_assoc]

/-- Members not containing `x` (the core at `x` in the manuscript). -/
def away (F : Family α) (x : α) : Family α := F.filter (x ∉ ·)

@[simp] theorem mem_away {F : Family α} {D : Finset α} {x : α} :
    D ∈ away F x ↔ D ∈ F ∧ x ∉ D := by simp [away]

theorem covers_insert_point {F : Family α} {D : Finset α} {x : α} :
    Covers F (insert x D) ↔ Covers (away F x) D := by
  unfold Covers
  simp only [mem_away, mem_insert]
  grind

theorem coverAtLeast_away {F : Family α} {t : ℕ} {x : α}
    (h : CoverAtLeast F (t + 1)) : CoverAtLeast (away F x) t := by
  intro D hD
  have := h (insert x D) (covers_insert_point.mpr hD)
  have := card_insert_le x D
  omega

/-- Split covers by membership of one available point. -/
theorem coversOf_succ {V : Finset α} {x : α} (hx : x ∈ V) (r : ℕ) (F : Family α) :
    coversOf V (r + 1) F = coversOf (V.erase x) (r + 1) F ∪
      (coversOf (V.erase x) r (away F x)).image (insert x) := by
  ext D
  simp only [mem_union, mem_image, mem_coversOf]
  constructor
  · rintro ⟨hV, hcard, hD⟩
    by_cases h : x ∈ D
    · right
      have he := insert_erase h
      refine ⟨D.erase x, ⟨erase_subset_erase x hV, ?_, ?_⟩, he⟩
      · rw [card_erase_of_mem h, hcard]; omega
      · apply covers_insert_point.mp
        rwa [he]
    · exact Or.inl ⟨subset_erase.mpr ⟨hV, h⟩, hcard, hD⟩
  · rintro (⟨hs, hc, hD⟩ | ⟨E, ⟨hs, hc, hE⟩, rfl⟩)
    · exact ⟨hs.trans (erase_subset ..), hc, hD⟩
    · obtain ⟨hsub, hnot⟩ := subset_erase.mp hs
      exact ⟨insert_subset hx hsub, by rw [card_insert_of_notMem hnot, hc],
        covers_insert_point.mpr hE⟩

theorem insert_image_card {S : Family α} {x : α} (h : ∀ D ∈ S, x ∉ D) :
    (S.image (insert x)).card = S.card := by
  apply card_image_of_injOn
  intro D hD E hE he
  simpa only [erase_insert (h D hD), erase_insert (h E hE)] using
    congrArg (fun A : Finset α => A.erase x) he

theorem card_coversOf_succ {V : Finset α} {x : α} (hx : x ∈ V) (r : ℕ) (F : Family α) :
    (coversOf V (r + 1) F).card = (coversOf (V.erase x) (r + 1) F).card +
      (coversOf (V.erase x) r (away F x)).card := by
  rw [coversOf_succ hx, card_union_of_disjoint, insert_image_card]
  · intro D hD
    exact (subset_erase.mp (mem_coversOf.mp hD).1).2
  · apply disjoint_left.mpr
    intro D hD hi
    obtain ⟨E, _, rfl⟩ := mem_image.mp hi
    exact (subset_erase.mp (mem_coversOf.mp hD).1).2 (mem_insert_self ..)

end Tau4Covering
