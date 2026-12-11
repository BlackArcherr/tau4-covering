module

public import Tau4Covering.Critical

/-! # Counting the non-transversals of a core -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- At fixed size, the non-transversals are the union of the powersets of the edge complements. -/
theorem misses_eq_biUnion (V : Finset α) (r : ℕ) (M : Family α) :
    misses V r M = M.biUnion (fun A => (V \ A).powersetCard r) := by
  ext P
  simp only [misses, mem_sdiff, mem_powersetCard, mem_coversOf, Covers, mem_biUnion]
  constructor
  · rintro ⟨⟨hs, hc⟩, h⟩
    have hh : ¬ ∀ A ∈ M, ∃ a ∈ P, a ∈ A := fun hh => h ⟨hs, hc, hh⟩
    push Not at hh
    obtain ⟨A, hA, ha⟩ := hh
    exact ⟨A, hA, fun x hx => mem_sdiff.mpr ⟨hs hx, ha _ hx⟩, hc⟩
  · rintro ⟨A, hA, hs, hc⟩
    refine ⟨⟨hs.trans sdiff_subset, hc⟩, ?_⟩
    rintro ⟨_, _, hh⟩
    obtain ⟨a, hp, ha⟩ := hh A hA
    exact (mem_sdiff.mp (hs hp)).2 ha

theorem misses_mono {V : Finset α} {r : ℕ} {S T : Family α} (hs : S ⊆ T) :
    misses V r S ⊆ misses V r T := by
  rw [misses_eq_biUnion, misses_eq_biUnion]
  exact biUnion_subset_biUnion_of_subset_left _ hs

theorem misses_union (V : Finset α) (r : ℕ) (S T : Family α) :
    misses V r (S ∪ T) = misses V r S ∪ misses V r T := by
  simp only [misses_eq_biUnion, union_biUnion]

/-- Counting (B1) for an arbitrary collection of edges, including zero remaining ground points. -/
theorem card_avoiding (V : Finset α) (r : ℕ) (M : Family α) (hV : ∀ A ∈ M, A ⊆ V) :
    ((V.powersetCard r).filter (fun P => ∀ A ∈ M, Disjoint P A)).card =
      (V.card - (M.biUnion id).card).choose r := by
  have he : (V.powersetCard r).filter (fun P => ∀ A ∈ M, Disjoint P A) =
      (V \ M.biUnion id).powersetCard r := by
    ext P
    simp only [mem_filter, mem_powersetCard, disjoint_left, subset_iff, mem_sdiff, mem_biUnion, id_eq]
    grind
  have h : M.biUnion id ⊆ V := biUnion_subset.mpr hV
  rw [he, card_powersetCard, card_sdiff_of_subset h]

/-- Union bound for the deficit from a full star. Any set meeting all three
blocks meets every member of the FOT core. -/
theorem Config.lower_bound_three_blocks {n k : ℕ} (c : Config (Fin n) k) (hk : 1 ≤ k) :
    6 + (n-1).choose (k-1) ≤ c.family.card + 3*(n-k).choose (k-1) := by
  let V := (univ : Finset (Fin n)).erase c.center
  let bad (B : Block (Fin n)) := (V \ B.pts).powersetCard (k-1)
  have incl : misses V (k-1) c.core ⊆ bad c.X ∪ bad c.Y ∪ bad c.Z := by
    intro P hP
    obtain ⟨hr, hcov⟩ := mem_sdiff.mp hP
    obtain ⟨hv, hc⟩ := mem_powersetCard.mp hr
    have hmiss : ¬ Covers c.core P := fun h => hcov (mem_coversOf.mpr ⟨hv, hc, h⟩)
    have hbad (B : Block (Fin n)) (h : ¬ ∃ x ∈ P, x ∈ B.pts) : P ∈ bad B := by
      exact mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hv hx, fun hb => h ⟨x, hx, hb⟩⟩, hc⟩
    by_cases hX : ∃ x ∈ P, x ∈ c.X.pts
    · by_cases hY : ∃ x ∈ P, x ∈ c.Y.pts
      · by_cases hZ : ∃ x ∈ P, x ∈ c.Z.pts
        · exact False.elim (hmiss (by
            simp only [Config.core, Config.covers_union, Config.covers_edges]
            exact ⟨⟨Or.inl hX, Or.inl hY⟩, Or.inl hZ⟩))
        · exact mem_union_right _ (hbad _ hZ)
      · exact mem_union_left _ (mem_union_right _ (hbad _ hY))
    · exact mem_union_left _ (mem_union_left _ (hbad _ hX))
  have hv : V.card = n-1 := by simp [V, card_erase_of_mem]
  have hkn : k ≤ n := by
    have hh := card_le_card (subset_erase.mpr ⟨subset_univ c.X.pts, c.outside.1⟩)
    change c.X.pts.card ≤ V.card at hh
    rw [c.sizes.1, hv] at hh
    have hp := c.center.isLt
    omega
  have hcard (B : Block (Fin n)) (ho : c.center ∉ B.pts) (hs : B.pts.card = k-1) :
      (bad B).card = (n-k).choose (k-1) := by
    unfold bad
    rw [card_powersetCard, card_sdiff_of_subset (subset_erase.mpr ⟨subset_univ _, ho⟩), hv, hs,
      show n-1-(k-1) = n-k by omega]
  have h := (card_le_card incl).trans (card_union_le ..)
  have h₂ := card_union_le (bad c.X) (bad c.Y)
  rw [hcard _ c.outside.2.2 c.sizes.2.2] at h
  rw [hcard _ c.outside.1 c.sizes.1, hcard _ c.outside.2.1 c.sizes.2.1] at h₂
  have hall := covers_add_misses V (k-1) c.core
  rw [hv] at hall
  rw [Config.family, card_star _ _ _ _ (fun _ => c.outside_core), c.card_core]
  change 6 + _ ≤ 6 + (coversOf V (k-1) c.core).card + _
  omega

end Tau4Covering
