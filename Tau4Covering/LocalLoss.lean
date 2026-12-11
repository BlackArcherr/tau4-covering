module

public import Tau4Covering.LinearExceptions

/-! # The loss of a cluster with two, three or more edges -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Every further distinct edge contributes all extensions of a cover of the
old edges that avoids the new edge. One point per old edge suffices. -/
theorem new_edge_increase {V A : Finset α} {S : Family α} {k r t : ℕ}
    (hk : ∀ B ∈ S, B.card = k) (hV : ∀ B ∈ S, B ⊆ V) (hne : A ∉ S)
    (hA : A.card = k) (haV : A ⊆ V) (ht : S.card ≤ t) (hroom : t ≤ V.card-k) (hr : t ≤ r) :
    (misses V r S).card + (V.card-k-t).choose (r-t) ≤ (misses V r (insert A S)).card := by
  classical
  have hex (i : {B // B ∈ S}) : ∃ a ∈ i.val, a ∉ A := by
    apply not_subset.mp
    intro hs
    have eq := eq_of_subset_of_card_le hs (by rw [hA, hk _ i.property])
    exact hne (eq ▸ i.property)
  choose f hf using hex
  let T := S.attach.image f
  have sub : T ⊆ V \ A := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_sdiff.mpr ⟨hV _ i.property (hf i).1,(hf i).2⟩
  have hc : T.card ≤ t := card_image_le.trans (by simpa using ht)
  obtain ⟨D,hTD,hD,hDc⟩ := exists_subsuperset_card_eq sub hc (by simpa [card_sdiff_of_subset haV,hA] using hroom)
  have hits : Covers S D := fun B hb => ⟨f ⟨B,hb⟩,
    hTD (mem_image_of_mem f (mem_attach _ ⟨B,hb⟩)),(hf ⟨B,hb⟩).1⟩
  have h := cover_loss_of_witness (r := r) (S := S) (T := insert A S) (subset_insert ..)
    (mem_insert_self ..) haV hD (hDc.trans_le hr) hits
  rw [hA,hDc] at h
  have h₁ := covers_add_misses V r S
  have h₂ := covers_add_misses V r (insert A S)
  omega

theorem pair_loss_identity {V A B : Finset α} {k r : ℕ}
    (hA : A ⊆ V) (hB : B ⊆ V) (ha : A.card = k) (hb : B.card = k) :
    (misses V r {A,B}).card + (V.card-k-(B \ A).card).choose r = 2*(V.card-k).choose r := by
  have hid := card_union_add_card_inter ((V \ A).powersetCard r) ((V \ B).powersetCard r)
  rw [avoiding_pair_card _ hA hB,card_powersetCard,card_powersetCard,card_sdiff_of_subset hA,
    card_sdiff_of_subset hB,ha,hb] at hid
  simp only [misses_eq_biUnion,biUnion_insert,singleton_biUnion]; omega

private theorem diff_pos {A B : Finset α} (hc : A.card = B.card) (hne : A ≠ B) :
    0 < (B \ A).card := card_pos.mpr (sdiff_nonempty.mpr fun h => hne (eq_of_subset_of_card_le h hc.le).symm)

/-- Basic price of a cluster with at least two edges. -/
theorem pair_loss_lower {V : Finset α} {S : Family α} {k r : ℕ}
    (hV : ∀ A ∈ S, A ⊆ V) (hk : ∀ A ∈ S, A.card = k) (hr : 2 ≤ r) (hS : 2 ≤ S.card) :
    (V.card-k).choose r + (V.card-k-1).choose (r-1) ≤ (misses V r S).card := by
  obtain ⟨A,ha,B,hb,hn⟩ := one_lt_card.mp hS
  have hp := pair_loss_identity (r := r) (hV _ ha) (hV _ hb) (hk _ ha) (hk _ hb)
  have hpas := avoidCount_step (V.card-k) r 0 hr
  simp only [Nat.sub_zero, Nat.zero_add] at hpas
  have hdist := diff_pos ((hk _ ha).trans (hk _ hb).symm) hn
  have hm := Nat.choose_le_choose r (by omega : V.card-k-(B \ A).card ≤ V.card-k-1)
  have hsub : {A,B} ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
  exact (by omega : _ ≤ (misses V r {A,B}).card).trans (card_le_card (misses_mono hsub))

/-- The extra cost of a third edge is at least the number of extensions of
two specified points outside that edge. -/
theorem three_loss_lower {V : Finset α} {S : Family α} {k r : ℕ}
    (hV : ∀ A ∈ S, A ⊆ V) (hk : ∀ A ∈ S, A.card = k) (hr : 2 ≤ r)
    (hroom : 2 ≤ V.card-k) (hS : 3 ≤ S.card) :
    (V.card-k).choose r + (V.card-k-1).choose (r-1) + (V.card-k-2).choose (r-2) ≤
      (misses V r S).card := by
  obtain ⟨A,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  have hc := card_erase_of_mem ha
  have hsub := erase_subset A S
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq (s := S.erase A) (n := 2) (by omega)
  have hTS := ht.trans hsub
  have h₂ := pair_loss_lower (S := T) (fun E he => hV _ (hTS he)) (fun E he => hk _ (hTS he)) hr htc.ge
  have hnew := new_edge_increase (S := T) (r := r) (fun E he => hk _ (hTS he)) (fun E he => hV _ (hTS he))
    (fun h => (mem_erase.mp (ht h)).1 rfl) (hk _ ha) (hV _ ha) htc.le hroom hr
  exact ((Nat.add_le_add_right h₂ _).trans hnew).trans
    (card_le_card (misses_mono (insert_subset ha hTS)))

/-- Four petals on a common (k-1)-set are impossible in a 3-critical family. -/
theorem Critical.at_most_three_on_base {M S : Family α} {X : Finset α} {k : ℕ}
    (hc : Critical M 3) (hSM : S ⊆ M) (hbase : ∀ A ∈ S, X ⊆ A)
    (hs : ∀ A ∈ S, A.card = k) (hx : X.card+1 = k) : S.card ≤ 3 := by
  classical
  obtain he | ⟨A,ha⟩ := S.eq_empty_or_nonempty
  · simp [he]
  have h := hc.2 A (hSM ha)
  unfold CoverAtLeast at h
  push Not at h
  obtain ⟨D,hd,hdc⟩ := h
  have hdis : Disjoint D A := by
    by_contra hn
    obtain ⟨a,had,haa⟩ := not_disjoint_iff.mp hn
    have := hc.1 D (by
      intro E he
      by_cases eq : E = A
      · exact ⟨a,had,eq ▸ haa⟩
      · exact hd E (mem_erase.mpr ⟨eq,he⟩))
    omega
  have hin : S.erase A ⊆ D.image (fun z => insert z X) := by
    intro B hB
    obtain ⟨hne,hBS⟩ := mem_erase.mp hB
    obtain ⟨z,hz,hzB⟩ := hd B (mem_erase.mpr ⟨hne,hSM hBS⟩)
    have hzx : z ∉ X := fun hh => disjoint_left.mp hdis hz (hbase _ ha hh)
    refine mem_image.mpr ⟨z,hz,eq_of_subset_of_card_le (insert_subset hzB (hbase _ hBS)) ?_⟩
    rw [hs _ hBS,card_insert_of_notMem hzx,hx]
  have hh := (card_le_card hin).trans card_image_le
  rw [card_erase_of_mem ha] at hh
  omega

end Tau4Covering
