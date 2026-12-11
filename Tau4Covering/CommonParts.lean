module

public import Tau4Covering.PartClassification

/-! # Membership and cover equivalences in §§6.1–6.2 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Lemma 6.1(a). Two distinct large common parts cannot fit into a single edge. -/
theorem mem_class_iff_contains {V : Finset α} {M S : Family α} (C : Finset (Family α)) {k K : ℕ}
    (eq : C.biUnion id=M) (dis : (C : Set (Family α)).PairwiseDisjoint (heart V))
    (large : ∀ T ∈ C, K≤(heart V T).card) (room : k<2*K) (sz : (M : Set (Finset α)).Sized k)
    (hs : S ∈ C) {E : Finset α} (he : E ∈ M) : E ∈ S ↔ heart V S ⊆ E := by
  refine ⟨heart_subset,fun incl => ?_⟩
  obtain ⟨T,ht,et⟩ := mem_biUnion.mp (eq ▸ he)
  by_contra no
  have ne : S≠T := fun e => no (e ▸ et)
  have bound := card_le_card (union_subset incl (heart_subset et : heart V T ⊆ E))
  rw [card_union_of_disjoint (dis hs ht ne),sz he] at bound
  have := large _ hs
  have := large _ ht
  omega

/-- Lemma 6.2 works for any family of classes. -/
theorem covers_iff_missed_petals (V D : Finset α) (C : Finset (Family α)) :
    Covers (C.biUnion id) D ↔ ∀ S ∈ C, Disjoint D (heart V S) → Covers (petals (heart V S) S) D := by
  constructor
  · intro cover S hs dis Q hQ
    obtain ⟨E,he,rfl⟩ := mem_image.mp hQ
    obtain ⟨x,hx,hE⟩ := cover E (mem_biUnion.mpr ⟨S,hs,he⟩)
    exact ⟨x,hx,mem_sdiff.mpr ⟨hE,disjoint_left.mp dis hx⟩⟩
  · intro petalsCover E he
    obtain ⟨S,hs,hE⟩ := mem_biUnion.mp he
    by_cases non : Disjoint D (heart V S)
    · obtain ⟨x,hx,h⟩ := petalsCover _ hs non _ (mem_image_of_mem _ hE)
      exact ⟨x,hx,(mem_sdiff.mp h).1⟩
    · obtain ⟨x,hx,h⟩ := not_disjoint_iff.mp non
      exact ⟨x,hx,heart_subset hE h⟩

/-- The unreduced count of Lemma 6.2, keeping all three actual tails. -/
theorem OrderedParts.actual_tail_count {V : Finset α} {M : Family α} {k cap : ℕ}
    (p : OrderedParts V M k cap) (r : ℕ) :
    let X := heart V p.S
    let Y := heart V p.T
    let Z := heart V p.R
    (coversOf V r M).card ≤ boxCount V.card r [X.card,Y.card,Z.card]+
      (coversOf (V \ X) r M).card+(coversOf (V \ Y) r M).card+(coversOf (V \ Z) r M).card := by
  let X := heart V p.S; let Y := heart V p.T; let Z := heart V p.R
  let B := coversOf V r ({X,Y,Z} : Family α)
  let tail (A : Finset α) := coversOf (V \ A) r M
  have sub : coversOf V r M ⊆ B ∪ tail X ∪ tail Y ∪ tail Z := by
    intro D hd
    obtain ⟨v,d,cov⟩ := mem_coversOf.mp hd
    have missed {A} (h : ¬∃ x ∈ D, x ∈ A) : D ∈ tail A :=
      mem_coversOf.mpr ⟨fun x hx => mem_sdiff.mpr ⟨v hx,fun ha => h ⟨x,hx,ha⟩⟩,d,cov⟩
    simp only [mem_union]
    by_cases x : ∃ a ∈ D, a ∈ X
    · by_cases y : ∃ a ∈ D, a ∈ Y
      · by_cases z : ∃ a ∈ D, a ∈ Z
        · exact Or.inl (Or.inl (Or.inl (mem_coversOf.mpr ⟨v,d,by simp [Covers,x,y,z]⟩)))
        · exact Or.inr (missed z)
      · exact Or.inl (Or.inr (missed y))
    · exact Or.inl (Or.inl (Or.inr (missed x)))
  have count := card_disjoint_blocks V [X,Y,Z] r (by simp [X,Y,Z,heart_subset_ground])
    (by simp [X,Y,Z,p.xy,p.yz,p.zx.symm])
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil] at count
  change B.card=_ at count
  have h := (card_le_card sub).trans (card_union_le ..)
  have a := card_union_le (B ∪ tail X) (tail Y)
  have b := card_union_le B (tail X)
  change _ ≤ boxCount V.card r [X.card,Y.card,Z.card]+(tail X).card+(tail Y).card+(tail Z).card
  omega
end Tau4Covering
