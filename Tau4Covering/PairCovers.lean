module

public import Tau4Covering.TwoPairCost
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Pair covers of the exceptional two-point petals -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Every mixed edge joins X to Y, with one optional exceptional edge inside X. -/
def MixedEdges (X Y J : Finset α) (H : Family α) : Prop :=
  ∀ E ∈ H, E=J ∨ ∃ x ∈ X, ∃ y ∈ Y, E={x,y}

structure PairGraph (X Y J : Finset α) (H : Family α) : Prop where
  disjoint : Disjoint X Y
  exceptional : J ⊆ X
  pair : J.card=2
  edges : MixedEdges X Y J H
  cover : CoverAtLeast H 2
  noCross : ∀ x ∈ X, ∀ y ∈ Y, ¬Covers H {x,y}

namespace PairGraph

variable {X Y J : Finset α} {H : Family α}

theorem inside (h : PairGraph X Y J H) {E} (he : E ∈ H) : E ⊆ X ∪ Y := by
  rcases h.edges E he with rfl | ⟨x,hx,y,hy,rfl⟩
  · exact h.exceptional.trans subset_union_left
  · exact insert_subset (mem_union_left _ hx) (singleton_subset_iff.mpr (mem_union_right _ hy))

theorem same_side (h : PairGraph X Y J H) {S : Finset α} (hs : S.card=2) (hc : Covers H S) :
    S ⊆ X ∨ S ⊆ Y := by
  obtain ⟨a,b,hn,rfl⟩ := card_eq_two.mp hs
  have inside (x) (hx : x ∈ ({a,b} : Finset α)) : x ∈ X ∪ Y := by
    by_contra hout
    have hh : Covers H (({a,b} : Finset α).erase x) := by
      intro E he
      obtain ⟨p,hp,hE⟩ := hc E he
      exact ⟨p,mem_erase.mpr ⟨fun eq => hout (eq ▸ h.inside he hE),hp⟩,hE⟩
    have bound := h.cover _ hh
    rw [card_erase_of_mem hx,card_pair hn] at bound; omega
  rcases mem_union.mp (inside a (by simp)) with ha | ha <;>
    rcases mem_union.mp (inside b (by simp)) with hb | hb
  · exact .inl (insert_subset ha (singleton_subset_iff.mpr hb))
  · exact False.elim (h.noCross a ha b hb hc)
  · exact False.elim (h.noCross b hb a ha (by rwa [Finset.pair_comm]))
  · exact .inr (insert_subset ha (singleton_subset_iff.mpr hb))

/-- The graph has at most two distinct two-point covers. -/
theorem at_most_two (h : PairGraph X Y J H) (S : Family α) (hp : ∀ D ∈ S, D.card=2 ∧ Covers H D) :
    S.card ≤ 2 := by
  let G := H.erase J
  let L := G.biUnion (· ∩ X)
  let R := G.biUnion (· ∩ Y)
  have sides {D} (hD : D ∈ S) : (D ⊆ X ∧ L ⊆ D) ∨ (D ⊆ Y ∧ R ⊆ D) := by
    obtain ⟨hc,hit⟩ := hp D hD
    have coverSide (K K' : Finset α) (hd : Disjoint K K') (hD : D ⊆ K)
        (cross : ∀ E ∈ G, ∃ a ∈ K, ∃ b ∈ K', E={a,b}) : G.biUnion (· ∩ K) ⊆ D := by
      intro z hz
      obtain ⟨E,he,hz⟩ := mem_biUnion.mp hz
      obtain ⟨a,ha,b,hb,hE⟩ := cross E he
      obtain ⟨u,hu,huE⟩ := hit E (mem_erase.mp he).2
      have hzK := (mem_inter.mp hz).2
      have hzE := (mem_inter.mp hz).1
      rw [hE] at huE hzE
      have h₁ : z ≠ b := fun e => disjoint_left.mp hd hzK (e ▸ hb)
      have h₂ : u ≠ b := fun e => disjoint_left.mp hd (hD hu) (e ▸ hb)
      simp only [mem_insert,mem_singleton] at huE hzE
      grind
    have cross (E) (he : E ∈ G) := (h.edges E (mem_erase.mp he).2).resolve_left (mem_erase.mp he).1
    rcases h.same_side hc hit with hx | hy
    · exact .inl ⟨hx,coverSide X Y h.disjoint hx cross⟩
    · refine .inr ⟨hy,coverSide Y X h.disjoint.symm hy ?_⟩
      intro E he
      obtain ⟨x,hx,y,hy,hE⟩ := cross E he
      exact ⟨y,hy,x,hx,hE.trans (Finset.pair_comm ..)⟩
  have hits (K) (hbool : K=X ∨ K=Y) : Covers G (G.biUnion (· ∩ K)) := by
    intro E he
    obtain ⟨x,hx,y,hy,hE⟩ := (h.edges E (mem_erase.mp he).2).resolve_left (mem_erase.mp he).1
    rcases hbool with rfl | rfl
    · exact ⟨x,mem_biUnion.mpr ⟨E,he,mem_inter.mpr ⟨by simp [hE],hx⟩⟩,by simp [hE]⟩
    · exact ⟨y,mem_biUnion.mpr ⟨E,he,mem_inter.mpr ⟨by simp [hE],hy⟩⟩,by simp [hE]⟩
  by_cases hj : J ∈ H
  · have allLeft {D} (hd : D ∈ S) : L ⊆ D := by
      rcases sides hd with hh | hh
      · exact hh.2
      · obtain ⟨z,hz,hJ⟩ := (hp D hd).2 J hj
        exact False.elim (disjoint_left.mp h.disjoint (h.exceptional hJ) (hh.1 hz))
    by_cases hL : 2 ≤ L.card
    · have hsub : S ⊆ {L} := fun D hd => mem_singleton.mpr
        (eq_of_subset_of_card_le (allLeft hd) ((hp D hd).1.le.trans hL)).symm
      have hh := card_le_card hsub; simp only [card_singleton] at hh; omega
    · have hnon : L.Nonempty := by
        by_contra! hzero
        obtain ⟨j,hjJ⟩ := card_pos.mp (by rw [h.pair]; decide : 0 < J.card)
        have small : Covers H {j} := by
          intro E he
          by_cases eq : E=J
          · exact ⟨j,by simp,eq ▸ hjJ⟩
          · obtain ⟨z,hz,_⟩ := hits X (.inl rfl) E (mem_erase.mpr ⟨eq,he⟩)
            change z ∈ L at hz; simp [hzero] at hz
        have := h.cover _ small; simp at this
      obtain ⟨p,heq⟩ := card_eq_one.mp (by have := card_pos.mpr hnon; omega : L.card=1)
      have hh (E) (he : E ∈ G) : p ∈ E := by
        obtain ⟨z,hz,he⟩ := hits X (.inl rfl) E he
        change z ∈ L at hz; rw [heq,mem_singleton] at hz; exact hz ▸ he
      have hpJ : p ∉ J := by
        intro hp
        have cov : Covers H {p} := fun E hE => ⟨p,by simp,by
          by_cases eq : E=J
          · exact eq ▸ hp
          · exact hh E (mem_erase.mpr ⟨eq,hE⟩)⟩
        have := h.cover _ cov; simp at this
      have incl : S ⊆ J.image (fun j => {p,j}) := by
        intro D hd
        obtain ⟨j,hjD,hjJ⟩ := (hp D hd).2 J hj
        have hne : p ≠ j := fun e => hpJ (e ▸ hjJ)
        have hpD := allLeft hd (show p ∈ L by simp [heq])
        exact mem_image.mpr ⟨j,hjJ,eq_of_subset_of_card_le (insert_subset hpD (singleton_subset_iff.mpr hjD))
          (by rw [card_pair hne,(hp D hd).1])⟩
      exact (card_le_card incl).trans (card_image_le.trans_eq h.pair)
  · have eq : G=H := erase_eq_of_notMem hj
    have l := hits X (.inl rfl); have r := hits Y (.inr rfl)
    change Covers G L at l; change Covers G R at r
    rw [eq] at l r
    have hl := h.cover L l; have hr := h.cover R r
    have incl : S ⊆ {L,R} := by
      intro D hd
      rcases sides hd with hh | hh
      · exact mem_insert.mpr (.inl (eq_of_subset_of_card_le hh.2 ((hp D hd).1.le.trans hl)).symm)
      · exact mem_insert.mpr (.inr (mem_singleton.mpr (eq_of_subset_of_card_le hh.2 ((hp D hd).1.le.trans hr)).symm))
    exact (card_le_card incl).trans card_le_two

end PairGraph

/-- A two-level branch tree has at most four distinct pair seeds. Each failed
seed needs at most two triples. If at most two seeds are covers, the combined
cost is bounded by two pair contributions and four triple contributions. -/
theorem pair_branch_bounds (F H : Family α) (Pcost U : ℕ) (large : 2*U ≤ Pcost)
    (hne : H.Nonempty) (two : CoverAtLeast H 2) (rank : ∀ E ∈ H, E.card=2)
    (hit : ∀ D ∈ F, Covers H D)
    (pairCount : ∀ S : Family α, (∀ D ∈ S, D.card=2 ∧ Covers H D) → S.card ≤ 2)
    (pCost : ∀ D : Finset α, D.card=2 → Covers H D → (extensions F D).card ≤ Pcost)
    (tCost : ∀ D : Finset α, D.card=3 → (extensions F D).card ≤ U) :
    F.card ≤ 2*Pcost+4*U ∧ (4*U ≤ Pcost → F.card ≤ 2*Pcost+2*U) := by
  classical
  obtain ⟨P,hP⟩ := hne
  have existsQ (x : α) : ∃ E ∈ H, x ∉ E := by
    by_contra! h; have := two {x} (fun E he => ⟨x,mem_singleton_self _,h E he⟩); simp at this
  choose Q hQ hmiss using existsQ
  let seeds : Family α := P.biUnion (fun x => (Q x).image (fun y => ({x,y} : Finset α)))
  have weight : seeds.card ≤ 4 := by
    have leaf (x : α) (_hx : x ∈ P) : ((Q x).image (fun y => ({x,y} : Finset α))).card ≤ 2 :=
      card_image_le.trans_eq (rank _ (hQ x))
    have hh := card_biUnion_le.trans ((sum_le_sum leaf).trans_eq (sum_const_nat (fun _ _ => rfl)))
    simpa [rank _ hP] using hh
  have seedSize {S} (hs : S ∈ seeds) : S.card=2 := by
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp he
    exact card_pair (fun e => hmiss x (e ▸ hy))
  let good := seeds.filter (Covers H)
  let bad := seeds.filter (fun S => ¬Covers H S)
  have counts := card_filter_add_card_filter_not (s := seeds) (Covers H)
  change good.card+bad.card=seeds.card at counts
  have goodCost := pairCount good (fun D h => ⟨seedSize (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
  have failcost (S) (hs : S ∈ bad) : (extensions F S).card ≤ 2*U := by
    obtain ⟨hs',hn⟩ := mem_filter.mp hs
    unfold Covers at hn; push Not at hn
    obtain ⟨E,he,hE⟩ := hn
    have hh := extensions_le_branches F S E (fun D h => by
      obtain ⟨z,hz,he'⟩ := hit D (mem_extensions.mp h).1 E he
      exact ⟨z,he',hz⟩) U (fun z hz => tCost (insert z S)
        (by rw [card_insert_of_notMem (fun h => hE _ h hz),seedSize hs']))
    rwa [rank E he] at hh
  have incl : F ⊆ good.biUnion (extensions F) ∪ bad.biUnion (extensions F) := by
    intro D hd
    obtain ⟨x,hxD,hx⟩ := hit D hd P hP
    obtain ⟨y,hyD,hy⟩ := hit D hd (Q x) (hQ x)
    have hs : {x,y} ∈ seeds := mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hy⟩
    have hh := mem_extensions.mpr ⟨hd,insert_subset hxD (singleton_subset_iff.mpr hyD)⟩
    by_cases h : Covers H {x,y}
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hs,h⟩,hh⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hs,h⟩,hh⟩)
  have hg := card_biUnion_le.trans ((sum_le_sum (s := good) (fun D hd =>
    pCost D (seedSize (mem_filter.mp hd).1) (mem_filter.mp hd).2)).trans_eq (sum_const_nat (fun _ _ => rfl)))
  have hb := card_biUnion_le.trans ((sum_le_sum failcost).trans_eq (sum_const_nat (fun _ _ => rfl)))
  have h := (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add hg hb))
  have bnd := Nat.mul_le_mul_right (2*U) (show bad.card ≤ 4-good.card by omega)
  constructor
  · rcases Nat.lt_trichotomy good.card 1 with h0 | h1 | h2
    · rw [show good.card=0 by omega] at h bnd; simp at h bnd; omega
    · rw [h1] at h bnd; simp at h bnd; omega
    · rw [show good.card=2 by omega] at h bnd; simp at h bnd; omega
  intro price
  rcases Nat.lt_trichotomy good.card 1 with h0 | h1 | h2
  · rw [show good.card=0 by omega] at h bnd; simp at h bnd; omega
  · rw [h1] at h bnd; simp at h bnd; omega
  · obtain ⟨P,Q,ne,eq⟩ := card_eq_two.mp (by omega : good.card=2)
    have facts {D} (hd : D ∈ good) : D.card=2 ∧ Covers H D :=
      ⟨seedSize (mem_filter.mp hd).1,(mem_filter.mp hd).2⟩
    obtain ⟨p,cp⟩ := facts (show P ∈ good by simp [eq])
    obtain ⟨q,cq⟩ := facts (show Q ∈ good by simp [eq])
    apply two_pair_cost F H Pcost U p q ne cp cq _ two rank hit pCost tCost
    intro D d cd
    by_contra! hne
    have hc := pairCount {D,P,Q} (by
      intro A ha; simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl|rfl <;> first | exact ⟨d,cd⟩ | exact ⟨p,cp⟩ | exact ⟨q,cq⟩)
    rw [card_triple_eq_three_iff.mpr ⟨hne.1,hne.2,ne⟩] at hc
    omega

theorem pair_branch_cost (F H : Family α) (Pcost U : ℕ) (large : 2*U ≤ Pcost)
    (hne : H.Nonempty) (two : CoverAtLeast H 2) (rank : ∀ E ∈ H, E.card=2)
    (hit : ∀ D ∈ F, Covers H D)
    (pairCount : ∀ S : Family α, (∀ D ∈ S, D.card=2 ∧ Covers H D) → S.card ≤ 2)
    (pCost : ∀ D : Finset α, D.card=2 → Covers H D → (extensions F D).card ≤ Pcost)
    (tCost : ∀ D : Finset α, D.card=3 → (extensions F D).card ≤ U) :
    F.card ≤ 2*Pcost+4*U :=
  (pair_branch_bounds F H Pcost U large hne two rank hit pairCount pCost tCost).1

end Tau4Covering
