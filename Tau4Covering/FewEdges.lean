module

public import Tau4Covering.ClusterTriples

/-! # Structure forced by covering number three on five and six edges -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- At least three edges avoid any point. Otherwise the remaining two edges
intersect and the whole family has a two-point cover. -/
theorem three_away_of_intersecting {M : Family α} (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (x : α) : 3 ≤ (away M x).card := by
  let R := away M x
  have hc : CoverAtLeast R 2 := coverAtLeast_away ht
  by_contra! h
  have sub : R ⊆ M := fun _ h => (mem_away.mp h).1
  rcases Nat.lt_trichotomy R.card 1 with h₀ | h₁ | h₂
  · have he : R = ∅ := card_eq_zero.mp (by omega)
    have := hc ∅ (by simp [he,Covers])
    simp at this
  · obtain ⟨A,hA⟩ := card_eq_one.mp h₁
    have ha : A ∈ R := by simp [hA]
    obtain ⟨a,ha,_⟩ := not_disjoint_iff.mp (hi (sub ha) (sub ha))
    have := hc {a} (by simp [hA,Covers,ha])
    simp at this
  · have hh : R.card = 2 := by change R.card < 3 at h; omega
    obtain ⟨A,B,hne,hR⟩ := card_eq_two.mp hh
    have ha : A ∈ R := by simp [hR]
    have hb : B ∈ R := by simp [hR]
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp (hi (sub ha) (sub hb))
    have := hc {a} (by simp [hR,Covers,ha,hb])
    simp at this

private theorem point_degree {M : Family α} (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (x : α) : (M.filter (x ∈ ·)).card + 3 ≤ M.card := by
  have hh := three_away_of_intersecting hi ht x
  have eq := card_filter_add_card_filter_not (s := M) (fun A => x ∈ A)
  change 3 ≤ (M.filter (x ∉ ·)).card at hh
  omega

private theorem triple_empty_five {M : Family α} (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (hm : M.card ≤ 5) {A B C : Finset α}
    (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    {x : α} (hx : x ∈ A) (hy : x ∈ B) (hz : x ∈ C) : False := by
  have hs : {A,B,C} ⊆ M.filter (x ∈ ·) := insert_subset (mem_filter.mpr ⟨ha,hx⟩)
    (insert_subset (mem_filter.mpr ⟨hb,hy⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,hz⟩)))
  have hh := card_le_card hs
  rw [card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩] at hh
  have := point_degree hi ht x
  omega

/-- Among five intersecting edges with covering number at least three, any
pair is at distance at least three. -/
theorem five_edges_far {M : Family α} (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (hm : M.card = 5) {A B : Finset α}
    (ha : A ∈ M) (hb : B ∈ M) (hne : A ≠ B) : 3 ≤ distance A B := by
  let S := (M.erase A).erase B
  have belong (i : {D // D ∈ S}) : i.val ≠ A ∧ i.val ≠ B ∧ i.val ∈ M := by
    obtain ⟨hB,h⟩ := mem_erase.mp i.property
    obtain ⟨hA,hM⟩ := mem_erase.mp h
    exact ⟨hA,hB,hM⟩
  have meet (i : {D // D ∈ S}) := not_disjoint_iff.mp (hi hb (belong i).2.2)
  choose f hf using meet
  have sub : S.attach.image f ⊆ B \ A := by
    intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_sdiff.mpr ⟨(hf i).1,fun hx => triple_empty_five hi ht hm.le ha hb
      (belong i).2.2 hne (belong i).1.symm (belong i).2.1.symm hx (hf i).1 (hf i).2⟩
  have inj : Function.Injective f := by
    intro i j he
    by_contra hh
    exact triple_empty_five hi ht hm.le hb (belong i).2.2 (belong j).2.2
      (belong i).2.1.symm (belong j).2.1.symm (fun h => hh (Subtype.ext h))
      (hf i).1 (hf i).2 (he.symm ▸ (hf j).2)
  have hc := card_le_card sub
  rw [card_image_of_injective _ inj, card_attach, show S.card = 3 by
    dsimp [S]; rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hb⟩),card_erase_of_mem ha,hm]] at hc
  exact hc

/-- In a six-edge family, a point common to three specified edges cannot
lie on any of the other three edges. -/
private theorem heart_avoids_rest {M T : Family α} {V : Finset α}
    (hi : (M : Set (Finset α)).Intersecting) (ht : CoverAtLeast M 3)
    (hm : M.card = 6) (hT : T ⊆ M) (hc : T.card = 3) {E : Finset α} (he : E ∈ M \ T) :
    Disjoint (heart V T) E := by
  apply disjoint_left.mpr
  intro x hx hxe
  obtain ⟨hem,hen⟩ := mem_sdiff.mp he
  have hs : insert E T ⊆ M.filter (x ∈ ·) := insert_subset (mem_filter.mpr ⟨hem,hxe⟩)
    (fun B hB => mem_filter.mpr ⟨hT hB,heart_subset hB hx⟩)
  have hh := card_le_card hs
  rw [card_insert_of_notMem hen,hc] at hh
  have := point_degree hi ht x
  omega

/-- In a critical six-edge configuration a triple cannot have a middle edge
at distance one from both neighbours. This excludes the three exceptional
triple shapes in the singleton–pair–triple case of B.10. -/
theorem six_edges_no_middle {M : Family α} (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (hm : M.card = 6) {V A B C : Finset α}
    (hV : A ⊆ V) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C)
    (szB : A.card = B.card) (szC : A.card = C.card) (hsize : 3 ≤ A.card)
    (h₁ : distance A B = 1) (h₂ : distance A C = 1) : False := by
  let T : Family α := {A,B,C}
  let K := heart V T
  let D := A \ K
  have hTm : T ⊆ M := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hTc : T.card = 3 := card_triple_eq_three_iff.mpr ⟨hab,hac,hbc⟩
  have hK : K = A ∩ B ∩ C := by ext; simp [K,heart,T]; grind
  have hD : D = (A \ B) ∪ (A \ C) := by ext; simp [D,hK]; tauto
  have hcB : (A \ B).card = 1 := (distance_symm szB).symm.trans h₁
  have hcC : (A \ C).card = 1 := (distance_symm szC).symm.trans h₂
  have hDc : D.card ≤ 2 := by simpa [hD,hcB,hcC] using card_union_le (A \ B) (A \ C)
  have hits (E) (hE : E ∈ M \ T) : ∃ a ∈ D, a ∈ E := by
    obtain ⟨a,hx,he⟩ := not_disjoint_iff.mp (hi ha (mem_sdiff.mp hE).1)
    exact ⟨a,mem_sdiff.mpr ⟨hx,fun h => disjoint_left.mp (heart_avoids_rest hi ht hm hTm hTc hE) h he⟩,he⟩
  by_cases hd2 : D.card = 2
  · have hit (Y : Finset α) (h : (A \ Y).card = 1) : ∃ z ∈ D, z ∈ Y := by
      by_contra! hn
      have hh := card_le_card (show D ⊆ A \ Y from fun z hz => mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hn z hz⟩)
      omega
    have hcov : Covers M D := by
      intro E hE
      by_cases he : E ∈ T
      · rcases (show E = A ∨ E = B ∨ E = C by simpa [T] using he) with rfl | rfl | rfl
        · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < D.card)
          exact ⟨z,hz,(mem_sdiff.mp hz).1⟩
        · exact hit _ hcB
        · exact hit _ hcC
      · exact hits E (mem_sdiff.mpr ⟨hE,he⟩)
    have := ht D hcov
    omega
  · have hKsub : K ⊆ A := heart_subset (S := T) (by simp [T])
    have hKsize := card_sdiff_add_card_eq_card hKsub
    change D.card + K.card = A.card at hKsize
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < K.card)
    have hcov : Covers M (insert z D) := by
      intro E hE
      by_cases he : E ∈ T
      · exact ⟨z,mem_insert_self ..,heart_subset he hz⟩
      · obtain ⟨a,hD,ha⟩ := hits E (mem_sdiff.mpr ⟨hE,he⟩)
        exact ⟨a,mem_insert_of_mem hD,ha⟩
    have := ht _ hcov
    have := card_insert_le z D
    omega

theorem at_least_five {M : Family α} (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) : 5 ≤ M.card := by
  obtain he | ⟨A,ha⟩ := M.eq_empty_or_nonempty
  · have := ht ∅ (by simp [he,Covers]); simp at this
  obtain ⟨x,_,_⟩ := not_disjoint_iff.mp (hi ha ha)
  have h₃ := (three_away_of_intersecting hi ht x).trans (card_le_card (filter_subset ..))
  obtain ⟨B,hB,C,hC,hne⟩ := one_lt_card.mp (by omega : 2 ≤ M.card)
  obtain ⟨y,hyB,hyC⟩ := not_disjoint_iff.mp (hi hB hC)
  have sub : {B,C} ⊆ M.filter (y ∈ ·) := insert_subset (mem_filter.mpr ⟨hB,hyB⟩)
    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hC,hyC⟩))
  have hh := card_le_card sub
  rw [card_pair hne] at hh
  have := point_degree hi ht y
  omega

end Tau4Covering
