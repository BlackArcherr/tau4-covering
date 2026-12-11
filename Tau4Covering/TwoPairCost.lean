module

public import Tau4Covering.Branching

/-! # The additional saving when a graph has two minimum pair covers -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- With two known pair covers, all covers outside their two upper shadows
are accounted for by at most two triple shadows. -/
theorem two_pair_remainder (F H : Family α) (u : ℕ) {P Q : Finset α}
    (hp : P.card=2) (hq : Q.card=2) (ne : P ≠ Q)
    (cp : Covers H P) (cq : Covers H Q)
    (onlyPairs : ∀ D, D.card=2 → Covers H D → D=P ∨ D=Q)
    (lower : CoverAtLeast H 2) (rank : ∀ E ∈ H, E.card=2)
    (hit : ∀ D ∈ F, Covers H D)
    (tcost : ∀ D, D.card=3 → (extensions F D).card ≤ u) :
    F.card ≤ (extensions F P ∪ extensions F Q).card+(if Disjoint P Q then 0 else 2*u) := by
  let base := extensions F P ∪ extensions F Q
  have extend {D S} (hd : D ∈ F) (hS : S ⊆ D) (hs : S=P ∨ S=Q) : D ∈ base := by
    rcases hs with rfl | rfl
    · exact mem_union_left _ (mem_extensions.mpr ⟨hd,hS⟩)
    · exact mem_union_right _ (mem_extensions.mpr ⟨hd,hS⟩)
  by_cases dis : Disjoint P Q
  · have incl : F ⊆ base := by
      intro D hd
      by_contra hn
      have nP := fun h => hn (extend hd h (Or.inl rfl))
      have nQ := fun h => hn (extend hd h (Or.inr rfl))
      have part {S : Finset α} (sz : S.card=2) (missing : ¬S ⊆ D) : (D ∩ S).card ≤ 1 := by
        have h := card_lt_card (ssubset_of_subset_of_ne (show D ∩ S ⊆ S from inter_subset_right) (fun e => missing
          (by calc S = D ∩ S := e.symm
                   _ ⊆ D := inter_subset_left)))
        omega
      let S := (D ∩ P) ∪ (D ∩ Q)
      have small : S.card ≤ 2 := (card_union_le ..).trans (by have := part hp nP; have := part hq nQ; omega)
      have cov : Covers H S := by
        intro E he
        obtain ⟨x,hx,hxe⟩ := cp E he
        obtain ⟨y,hy,hye⟩ := cq E he
        have xy : x ≠ y := fun e => disjoint_left.mp dis hx (e ▸ hy)
        have eq : {x,y}=E := eq_of_subset_of_card_le (insert_subset hxe (singleton_subset_iff.mpr hye))
          (by rw [card_pair xy,rank _ he])
        obtain ⟨z,hz,hze⟩ := hit D hd E he
        rw [← eq] at hze
        rcases mem_insert.mp hze with rfl | h
        · exact ⟨_,mem_union_left _ (mem_inter.mpr ⟨hz,hx⟩),hxe⟩
        · obtain rfl := mem_singleton.mp h
          exact ⟨_,mem_union_right _ (mem_inter.mpr ⟨hz,hy⟩),hye⟩
      exact hn (extend hd (union_subset inter_subset_left inter_subset_left) (onlyPairs S (small.antisymm (lower _ cov)) cov))
    simpa only [dis,ite_true,Nat.add_zero] using card_le_card incl
  simp only [dis,ite_false]
  change F.card ≤ base.card+2*u
  obtain ⟨x,hxP,hxQ⟩ := not_disjoint_iff.mp dis
  have left (R : Finset α) (sz : R.card=2) (mem : x ∈ R) : ∃ a, a ≠ x ∧ R={x,a} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (R.erase x).card=1 by rw [card_erase_of_mem mem,sz])
    have hn := notMem_erase x R
    rw [ha] at hn
    exact ⟨a,fun h => hn (h ▸ mem_singleton_self _),by rw [← ha,insert_erase mem]⟩
  obtain ⟨a,hax,rfl⟩ := left P hp hxP
  obtain ⟨b,hbx,rfl⟩ := left Q hq hxQ
  have ab : a ≠ b := fun e => ne (by rw [e])
  have other {E} (he : E ∈ H) (no : x ∉ E) : E={a,b} := by
    have force (z : α) (hh : Covers H {x,z}) : z ∈ E := by
      obtain ⟨w,hw,hwE⟩ := hh _ he
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl <;> first | exact False.elim (no hwE) | exact hwE
    exact (eq_of_subset_of_card_le (insert_subset (force a cp) (singleton_subset_iff.mpr (force b cq)))
      (by rw [rank _ he,card_pair ab])).symm
  have habH : {a,b} ∈ H := by
    by_contra h
    have cov : Covers H {x} := by
      intro E he
      exact ⟨x,by simp,by by_contra n; exact h (other he n ▸ he)⟩
    have := lower _ cov; simp at this
  let N := (H.filter (x ∈ ·)).biUnion (fun E => E.erase x)
  have xN : x ∉ N := by simp [N]
  have forced (D : Finset α) (hd : D ∈ F) (no : x ∉ D) : N ⊆ D := by
    intro w hw
    obtain ⟨E,he,hwe⟩ := mem_biUnion.mp hw
    obtain ⟨he,hxE⟩ := mem_filter.mp he
    obtain ⟨hne,hwE⟩ := mem_erase.mp hwe
    have eq : {w,x}=E := eq_of_subset_of_card_le (insert_subset hwE (singleton_subset_iff.mpr hxE))
      (by rw [rank _ he,card_pair hne])
    obtain ⟨z,hz,hzE⟩ := hit D hd E he
    rw [← eq] at hzE
    rcases mem_insert.mp hzE with rfl | h
    · exact hz
    · exact False.elim (no (mem_singleton.mp h ▸ hz))
  have triple (z : α) (hz : z=a ∨ z=b) : ∃ S ⊆ insert z N, S.card=3 := by
    have cov : Covers H (insert z N) := by
      intro E he
      by_cases hx : x ∈ E
      · obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (E.erase x).card by rw [card_erase_of_mem hx,rank _ he]; decide)
        exact ⟨w,mem_insert_of_mem (mem_biUnion.mpr ⟨E,mem_filter.mpr ⟨he,hx⟩,hw⟩),(mem_erase.mp hw).2⟩
      · exact ⟨z,mem_insert_self ..,by rw [other he hx]; simpa using hz⟩
    apply exists_subset_card_eq
    by_contra! h
    have pairs := onlyPairs _ (by have := lower _ cov; omega) cov
    have xn : x ∉ insert z N := by rcases hz with rfl|rfl <;> simp [Ne.symm hax,Ne.symm hbx,xN]
    rcases pairs with h|h <;> simp [h] at xn
  obtain ⟨S,hS,sS⟩ := triple a (.inl rfl)
  obtain ⟨R,hR,sR⟩ := triple b (.inr rfl)
  have incl : F ⊆ base ∪ (extensions F S ∪ extensions F R) := by
    intro D hd
    obtain ⟨z,hz,hze⟩ := hit D hd _ habH
    simp only [mem_insert,mem_singleton] at hze
    by_cases hx : x ∈ D
    · apply mem_union_left
      rcases hze with rfl | rfl
      · exact extend hd (insert_subset hx (singleton_subset_iff.mpr hz)) (.inl rfl)
      · exact extend hd (insert_subset hx (singleton_subset_iff.mpr hz)) (.inr rfl)
    · apply mem_union_right
      rcases hze with rfl | rfl
      · exact mem_union_left _ (mem_extensions.mpr ⟨hd,hS.trans (insert_subset hz (forced D hd hx))⟩)
      · exact mem_union_right _ (mem_extensions.mpr ⟨hd,hR.trans (insert_subset hz (forced D hd hx))⟩)
  have h := (card_le_card incl).trans (card_union_le ..)
  have hh := card_union_le (extensions F S) (extensions F R)
  have := tcost S sS; have := tcost R sR
  omega

theorem two_pair_cost (F H : Family α) (p u : ℕ) {P Q : Finset α}
    (hp : P.card=2) (hq : Q.card=2) (ne : P ≠ Q)
    (cp : Covers H P) (cq : Covers H Q)
    (onlyPairs : ∀ D, D.card=2 → Covers H D → D=P ∨ D=Q)
    (lower : CoverAtLeast H 2) (rank : ∀ E ∈ H, E.card=2)
    (hit : ∀ D ∈ F, Covers H D)
    (pcost : ∀ D, D.card=2 → Covers H D → (extensions F D).card ≤ p)
    (tcost : ∀ D, D.card=3 → (extensions F D).card ≤ u) :
    F.card ≤ 2*p+2*u := by
  have b := two_pair_remainder F H u hp hq ne cp cq onlyPairs lower rank hit tcost
  have pP := pcost P hp cp
  have pQ := pcost Q hq cq
  have union := card_union_le (extensions F P) (extensions F Q)
  split_ifs at b <;> omega

/-- If the graph has a unique pair cover, every remaining cover contains
one of at most three fixed triples. The three cases distinguish which of
the two vertices the cover misses. -/
theorem one_pair_cost (F H : Family α) (u : ℕ) {P : Finset α} (hp : P.card=2) (cp : Covers H P)
    (unique : ∀ D, D.card=2 → Covers H D → D=P)
    (lower : CoverAtLeast H 2) (rank : ∀ E ∈ H, E.card=2)
    (hit : ∀ D ∈ F, Covers H D)
    (tcost : ∀ D, D.card=3 → (extensions F D).card ≤ u) :
    F.card ≤ (extensions F P).card+3*u := by
  obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp hp
  let N (x : α) (y : α) := (H.filter (fun E => x ∈ E ∧ y ∉ E)).biUnion (fun E => E.erase x)
  have avoids {x y : α} : x ∉ N x y ∧ y ∉ N x y := by
    constructor
    · simp [N]
    · intro h
      obtain ⟨E,he,hm⟩ := mem_biUnion.mp h
      exact (mem_filter.mp he).2.2 (mem_erase.mp hm).2
  have force {x y : α} {D : Finset α} (hD : D ∈ F) (no : x ∉ D) : N x y ⊆ D := by
    intro w hw; obtain ⟨E,he,we⟩ := mem_biUnion.mp hw
    obtain ⟨edge,hx,_⟩ := mem_filter.mp he
    obtain ⟨wx,hw⟩ := mem_erase.mp we
    have e : {w,x}=E := eq_of_subset_of_card_le (insert_subset hw (singleton_subset_iff.mpr hx))
      (by rw [rank _ edge,card_pair wx])
    obtain ⟨z,hz,ze⟩ := hit D hD E edge
    rw [← e] at ze
    rcases mem_insert.mp ze with rfl|h; exacts [hz,False.elim (no (mem_singleton.mp h ▸ hz))]
  have oneHit {x y : α} {E : Finset α} (hE : E ∈ H) (hx : x ∈ E) (hy : y ∉ E) :
      ∃ z ∈ N x y, z ∈ E := by
    obtain ⟨z,h⟩ := card_pos.mp (show 0<(E.erase x).card by rw [card_erase_of_mem hx,rank _ hE]; decide)
    exact ⟨z,mem_biUnion.mpr ⟨E,mem_filter.mpr ⟨hE,hx,hy⟩,h⟩,(mem_erase.mp h).2⟩
  have triple {S : Finset α} (cov : Covers H S) (ne : S≠{a,b}) : ∃ T ⊆ S, T.card=3 := by
    apply exists_subset_card_eq
    by_contra! h
    exact ne (unique _ (by have := lower S cov; omega) cov)
  have root (E) (h : E ∈ H) : a ∈ E ∨ b ∈ E := by
    obtain ⟨z,hz,he⟩ := cp E h
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl <;> simp [he]
  have sides {x y : α} (e : {x,y}=({a,b} : Finset α)) (xy : x≠y) : ∃ T ⊆ insert x (N y x), T.card=3 := by
    apply triple
    · intro E he
      by_cases hx : x ∈ E
      · exact ⟨x,mem_insert_self ..,hx⟩
      · have cover : Covers H {x,y} := e ▸ cp
        obtain ⟨z,hz,ze⟩ := cover E he
        have hy : y ∈ E := by rcases mem_insert.mp hz with rfl|h; exacts [False.elim (hx ze),mem_singleton.mp h ▸ ze]
        obtain ⟨z,hN,he'⟩ := oneHit he hy hx; exact ⟨z,mem_insert_of_mem hN,he'⟩
    · intro h
      have hy : y ∈ ({a,b} : Finset α) := e ▸ (by simp : y ∈ ({x,y} : Finset α))
      rw [← h] at hy
      exact (avoids (x := y) (y := x)).1 ((mem_insert.mp hy).resolve_left xy.symm)
  obtain ⟨S,hS,s₃⟩ := sides rfl ab
  obtain ⟨T,hT,t₃⟩ := sides (show ({b,a} : Finset α)={a,b} from pair_comm b a) ab.symm
  let rem := F.filter (fun D => a ∉ D ∧ b ∉ D)
  have remCost : rem.card≤u := by
    by_cases empty : rem=∅
    · simp [empty]
    obtain ⟨D,hD⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨hd,ha,hb⟩ := mem_filter.mp hD
    have cov : Covers H (N a b ∪ N b a) := by
      intro E he
      rcases root E he with aE|bE
      · by_cases bE : b ∈ E
        · have e : {a,b}=E := eq_of_subset_of_card_le (insert_subset aE (singleton_subset_iff.mpr bE)) (by rw [hp,rank _ he])
          obtain ⟨z,hz,ze⟩ := hit D hd E he
          rw [← e] at ze; rcases mem_insert.mp ze with rfl|h; exacts [False.elim (ha hz),False.elim (hb (mem_singleton.mp h ▸ hz))]
        · obtain ⟨z,hm,hz⟩ := oneHit he aE bE; exact ⟨z,mem_union_left _ hm,hz⟩
      · by_cases aE : a ∈ E
        · exact ⟨b,by
            exfalso
            have e : {a,b}=E := eq_of_subset_of_card_le (insert_subset aE (singleton_subset_iff.mpr bE)) (by rw [hp,rank _ he])
            obtain ⟨z,hz,ze⟩ := hit D hd E he
            rw [← e] at ze; rcases mem_insert.mp ze with rfl|h; exacts [ha hz,hb (mem_singleton.mp h ▸ hz)],bE⟩
        · obtain ⟨z,hm,hz⟩ := oneHit he bE aE; exact ⟨z,mem_union_right _ hm,hz⟩
    have ne' : N a b ∪ N b a ≠ {a,b} := by
      intro e
      have mem : a ∈ N a b ∪ N b a := by rw [e]; simp
      exact (mem_union.mp mem).elim (avoids (x := a) (y := b)).1 (avoids (x := b) (y := a)).2
    obtain ⟨R,hR,r₃⟩ := triple cov ne'
    have inc : rem ⊆ extensions F R := by
      intro D hD; obtain ⟨hd,ha,hb⟩ := mem_filter.mp hD
      exact mem_extensions.mpr ⟨hd,hR.trans (union_subset (force hd ha) (force hd hb))⟩
    exact (card_le_card inc).trans (tcost R r₃)
  have sub : F ⊆ (extensions F {a,b} ∪ extensions F S) ∪ (extensions F T ∪ rem) := by
    intro D hd
    by_cases aD : a ∈ D <;> by_cases bD : b ∈ D
    · exact mem_union_left _ (mem_union_left _ (mem_extensions.mpr ⟨hd,insert_subset aD (singleton_subset_iff.mpr bD)⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_extensions.mpr ⟨hd,hS.trans (insert_subset aD (force hd bD))⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_extensions.mpr ⟨hd,hT.trans (insert_subset bD (force hd aD))⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hd,aD,bD⟩))
  have h := (card_le_card sub).trans (card_union_le ..)
  have := card_union_le (extensions F {a,b}) (extensions F S)
  have := card_union_le (extensions F T) rem
  have := tcost S s₃; have := tcost T t₃
  omega

end Tau4Covering
