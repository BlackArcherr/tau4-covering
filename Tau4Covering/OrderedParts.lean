module

public import Tau4Covering.PartTails

/-! # The three parts in order of increasing defect -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

structure OrderedParts (V : Finset α) (M : Family α) (k : ℕ) (cap : ℕ := 15) where
  S : Family α
  T : Family α
  R : Family α
  cover : S ∪ T ∪ R = M
  nonempty : S.Nonempty ∧ T.Nonempty ∧ R.Nonempty
  large : k-cap ≤ (heart V S).card ∧ k-cap ≤ (heart V T).card ∧ k-cap ≤ (heart V R).card
  xy : Disjoint (heart V S) (heart V T)
  yz : Disjoint (heart V T) (heart V R)
  zx : Disjoint (heart V R) (heart V S)
  order : k-(heart V S).card ≤ k-(heart V T).card ∧ k-(heart V T).card ≤ k-(heart V R).card

theorem ThreeParts.ordered {V : Finset α} {M : Family α} {k : ℕ} (p : ThreeParts V M k) :
    Nonempty (OrderedParts V M k) := by
  obtain ⟨S,T,R,he,hn₁,hn₂,hn₃,ord⟩ := sorted_three_by (fun S => k-(heart V S).card) p.groups p.count
  have hs : S ∈ p.groups := by simp [he]
  have ht : T ∈ p.groups := by simp [he]
  have hr : R ∈ p.groups := by simp [he]
  exact ⟨⟨S,T,R,by simpa [he,union_assoc] using p.union_eq,
    ⟨p.nonempty S hs,p.nonempty T ht,p.nonempty R hr⟩,⟨p.large S hs,p.large T ht,p.large R hr⟩,
    p.disjoint hs ht hn₁,p.disjoint ht hr hn₃,p.disjoint hr hs hn₂.symm,ord⟩⟩

theorem CorePartition.ordered {V : Finset α} {M : Family α} {k L q : ℕ} (p : CorePartition V M k L q) :
    Nonempty (OrderedParts V M k (2*L+q-1)) := by
  obtain ⟨S,T,R,he,hn₁,hn₂,hn₃,ord⟩ := sorted_three_by (fun S => k-(heart V S).card) p.groups p.count
  have hs : S ∈ p.groups := by simp [he]
  have ht : T ∈ p.groups := by simp [he]
  have hr : R ∈ p.groups := by simp [he]
  exact ⟨⟨S,T,R,by simpa [he,union_assoc] using p.union_eq,
    ⟨p.nonempty S hs,p.nonempty T ht,p.nonempty R hr⟩,⟨p.large S hs,p.large T ht,p.large R hr⟩,
    p.disjoint hs ht hn₁,p.disjoint ht hr hn₃,p.disjoint hr hs hn₂.symm,ord⟩⟩

theorem members_of_parts {S T R M : Family α} (e : S ∪ T ∪ R = M) :
    S ⊆ M ∧ T ⊆ M ∧ R ⊆ M := e ▸ ⟨subset_union_left.trans subset_union_left,
      subset_union_right.trans subset_union_left,subset_union_right⟩

theorem singleton_full_heart {V : Finset α} {S : Family α} {k : ℕ} (hne : S.Nonempty)
    (hs : ∀ A ∈ S, A.card=k) (hc : (heart V S).card = k) : S={heart V S} := by
  have eq (A) (ha : A ∈ S) : A=heart V S := (eq_of_subset_of_card_le (heart_subset ha) ((hs A ha).trans hc.symm).le).symm
  obtain ⟨A,ha⟩ := hne
  exact Finset.Subset.antisymm (fun E he => mem_singleton.mpr (eq E he)) (singleton_subset_iff.mpr (eq A ha ▸ ha))

/-- A heart of defect one has at least two distinct single-point petals. -/
theorem one_defect_petals {V : Finset α} {S : Family α} {k : ℕ} (hne : S.Nonempty)
    (supp : ∀ A ∈ S, A ⊆ V) (hs : ∀ A ∈ S, A.card=k) (hc : (heart V S).card+1=k) :
    ∃ P, 2 ≤ P.card ∧ S=petalEdges (heart V S) P := by
  obtain ⟨P,hP,eq⟩ := petals_of_heart hs hc
  suffices hh : 2 ≤ S.card by exact ⟨P,hP ▸ hh,eq⟩
  have hpos := card_pos.mpr hne
  by_contra! h
  obtain ⟨A,ha⟩ := card_eq_one.mp (by omega : S.card=1)
  have hA : A ∈ S := by simp [ha]
  have sub := supp A hA
  have he : heart V S=A := by rw [ha]; ext; simp [heart]; grind
  have := hs _ hA; rw [he] at hc; omega

/-- Count by which of the three bases a transversal misses. -/
theorem OrderedParts.general_tail_upper {V : Finset α} {M : Family α} {k cap : ℕ} (p : OrderedParts V M k cap)
    (hk : 4 ≤ k) (hn : 3*k ≤ V.card) (ht : CoverAtLeast M 3)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) :
    let X := heart V p.S
    let Y := heart V p.T
    let Z := heart V p.R
    (coversOf V (k-1) M).card ≤ boxCount V.card (k-1) [X.card,Y.card,Z.card] +
      tailBound (V.card-k) k (k-X.card) + tailBound (V.card-k) k (k-Y.card) +
      tailBound (V.card-k) k (k-Z.card) := by
  let X := heart V p.S; let Y := heart V p.T; let Z := heart V p.R
  let r := k-1
  let B := coversOf V r ({X,Y,Z} : Family α)
  let tail (A : Finset α) := coversOf (V \ A) r M
  have hsub : coversOf V r M ⊆ B ∪ tail X ∪ tail Y ∪ tail Z := by
    intro D hd
    obtain ⟨hDV,hDc,hcov⟩ := mem_coversOf.mp hd
    have miss {A} (h : ¬∃ x ∈ D, x ∈ A) : D ∈ tail A :=
      mem_coversOf.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hDV hx,fun ha => h ⟨x,hx,ha⟩⟩,hDc,hcov⟩
    by_cases hX : ∃ x ∈ D, x ∈ X
    · by_cases hY : ∃ x ∈ D, x ∈ Y
      · by_cases hZ : ∃ x ∈ D, x ∈ Z
        · apply mem_union_left; apply mem_union_left; apply mem_union_left
          exact mem_coversOf.mpr ⟨hDV,hDc,by simp [Covers,hX,hY,hZ]⟩
        · exact mem_union_right _ (miss hZ)
      · exact mem_union_left _ (mem_union_right _ (miss hY))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (miss hX)))
  have count := card_disjoint_blocks V [X,Y,Z] r (by
    simp [X,Y,Z,heart_subset_ground]) (by simp [X,Y,Z,p.xy,p.yz,p.zx.symm])
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil] at count
  change B.card=_ at count
  obtain ⟨hS,hT,hR⟩ := members_of_parts p.cover
  have c₁ := general_part_tail_bound hk hn hS p.nonempty.1 ht rank supp
  have c₂ := general_part_tail_bound hk hn hT p.nonempty.2.1 ht rank supp
  have c₃ := general_part_tail_bound hk hn hR p.nonempty.2.2 ht rank supp
  have hh := (card_le_card hsub).trans (card_union_le ..)
  have h₂ := card_union_le (B ∪ tail X) (tail Y)
  have h₁ := card_union_le B (tail X)
  change (tail X).card ≤ _ at c₁
  change (tail Y).card ≤ _ at c₂
  change (tail Z).card ≤ _ at c₃
  change (coversOf V r M).card ≤ boxCount V.card r [X.card,Y.card,Z.card]+_+_+_
  omega

theorem OrderedParts.tail_upper {V : Finset α} {M : Family α} {k : ℕ} (p : OrderedParts V M k)
    (hk : 1000 ≤ k) (hn : 12*k-1 ≤ V.card) (ht : CoverAtLeast M 3)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) :
    let X := heart V p.S
    let Y := heart V p.T
    let Z := heart V p.R
    (coversOf V (k-1) M).card ≤ boxCount V.card (k-1) [X.card,Y.card,Z.card] +
      tailBound (V.card-k) k (k-X.card) + tailBound (V.card-k) k (k-Y.card) +
      tailBound (V.card-k) k (k-Z.card) :=
  p.general_tail_upper (by omega) (by omega) ht rank supp

end Tau4Covering
