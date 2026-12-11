module

public import Tau4Covering.LocalLoss

/-! # The loss of clusters beyond a three-edge sunflower -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def distance (A B : Finset α) : ℕ := (B \ A).card

theorem distance_symm {A B : Finset α} (h : A.card = B.card) : distance A B = distance B A := by
  have ha := card_sdiff_add_card A B
  have hb := card_sdiff_add_card B A
  rw [union_comm B A] at hb
  unfold distance; omega

theorem distance_pos {A B : Finset α} (h : A.card = B.card) (hne : A ≠ B) : 0 < distance A B :=
  card_pos.mpr (sdiff_nonempty.mpr fun hs => hne (eq_of_subset_of_card_le hs h.le).symm)

theorem sort_triple {S : Family α} {k : ℕ} (hc : S.card = 3) (hk : ∀ A ∈ S, A.card = k) :
    ∃ A B C : Finset α, S = {A,B,C} ∧ A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
      distance A B ≤ distance A C ∧ distance A C ≤ distance B C := by
  obtain ⟨A,B,C,hab,hac,hbc,rfl⟩ := card_eq_three.mp hc
  have ha := hk A (by simp)
  have hb := hk B (by simp)
  have hc := hk C (by simp)
  have e₁ := distance_symm (ha.trans hb.symm)
  have e₂ := distance_symm (ha.trans hc.symm)
  have e₃ := distance_symm (hb.trans hc.symm)
  have perm (A B C : Finset α) : {A,B,C} = ({B,A,C} : Family α) ∧ {A,B,C} = ({B,C,A} : Family α) := by
    constructor <;> ext x <;> simp only [mem_insert,mem_singleton] <;> tauto
  have hp := perm A B C
  have hq := perm B C A
  have hr := perm C A B
  rcases le_total (distance A B) (distance A C) with h | h <;>
    rcases le_total (distance A C) (distance B C) with h' | h'
  · exact ⟨A,B,C,rfl,hab,hac,hbc,h,h'⟩
  · by_cases hh : distance A B ≤ distance B C
    · exact ⟨B,A,C,hp.1,hab.symm,hbc,hac,by omega,by omega⟩
    · exact ⟨B,C,A,hp.2,hbc,hab.symm,hac.symm,by omega,by omega⟩
  · by_cases hh : distance A B ≤ distance B C
    · exact ⟨A,C,B,(hr.1.symm.trans hr.2).symm,hac,hab,hbc.symm,by omega,by omega⟩
    · exact ⟨C,A,B,hr.2.symm,hac.symm,hbc.symm,hab,by omega,by omega⟩
  · exact ⟨C,B,A,hp.2.trans hq.1,hbc.symm,hac.symm,hab.symm,by omega,by omega⟩

private theorem close_middle {A B C : Finset α} (hab : A.card = B.card) (hac : A.card = C.card)
    (h₁ : distance A B = 1) (h₂ : distance A C = 1) :
    A ⊆ B ∪ C ∨ A.card ≤ (A ∩ B ∩ C).card + 1 := by
  by_cases hs : A ⊆ B ∪ C
  · exact Or.inl hs
  obtain ⟨a,ha,hn⟩ := not_subset.mp hs
  have hB := card_eq_one.mp ((distance_symm hab).symm.trans h₁)
  have hC := card_eq_one.mp ((distance_symm hac).symm.trans h₂)
  obtain ⟨b,hb⟩ := hB
  obtain ⟨c,hc⟩ := hC
  have hnb : a ∉ B := fun h => hn (mem_union_left _ h)
  have hnc : a ∉ C := fun h => hn (mem_union_right _ h)
  have eqB : a = b := mem_singleton.mp (hb ▸ mem_sdiff.mpr ⟨ha,hnb⟩)
  have eqC : a = c := mem_singleton.mp (hc ▸ mem_sdiff.mpr ⟨ha,hnc⟩)
  have hsub : A.erase a ⊆ A ∩ B ∩ C := by
    intro x hx
    obtain ⟨hne,hxA⟩ := mem_erase.mp hx
    have forced {Y : Finset α} (h : A \ Y = {a}) : x ∈ Y := by
      by_contra hn
      exact hne (mem_singleton.mp (h ▸ mem_sdiff.mpr ⟨hxA,hn⟩))
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hxA,forced (eqB.symm ▸ hb)⟩,forced (eqC.symm ▸ hc)⟩
  have hh := card_le_card hsub
  rw [card_erase_of_mem ha] at hh
  exact Or.inr (by omega)

/-- A triple with no (k-1)-point common part costs at least 3U-2q(1)U. -/
theorem nonstar_triple {V : Finset α} {S : Family α} {k r : ℕ}
    (hV : ∀ A ∈ S, A ⊆ V) (hk : ∀ A ∈ S, A.card = k) (hc : S.card = 3) (hr : 3 ≤ r)
    (hbase : (heart V S).card+1 < k) :
    3*(V.card-k).choose r ≤ (misses V r S).card + 2*(V.card-k-1).choose r := by
  obtain ⟨A,B,C,rfl,hn₁,hn₂,_,hd₁,hd₂⟩ := sort_triple hc hk
  have ha := hk A (by simp)
  have hb := hk B (by simp)
  have hC := hk C (by simp)
  have hVA := hV A (by simp)
  have hVB := hV B (by simp)
  have hVC := hV C (by simp)
  have hp := distance_pos (ha.trans hb.symm) hn₁
  by_cases hd : 2 ≤ distance A C
  · have hh := three_edge_loss hr hVA hVB hVC ha hb hC hp hd hd₂
    omega
  have hmid := close_middle (ha.trans hb.symm) (ha.trans hC.symm) (by omega) (by omega)
  rcases hmid with hsub | hh
  · let E (A : Finset α) := (V \ A).powersetCard r
    have hin : E B ∩ E C ⊆ E A := by
      intro P hP
      obtain ⟨hh,hp⟩ := mem_powersetCard.mp (by simpa only [E,avoiding_inter] using hP : P ∈ (V \ (B ∪ C)).powersetCard r)
      exact mem_powersetCard.mpr ⟨fun a h => mem_sdiff.mpr
        ⟨(mem_sdiff.mp (hh h)).1,fun hA => (mem_sdiff.mp (hh h)).2 (hsub hA)⟩,hp⟩
    have heq : E A ∩ E B ∩ E C = E B ∩ E C := by rw [inter_assoc, inter_eq_right.mpr hin]
    have hsum := card_triple_union (E A) (E B) (E C)
    rw [heq] at hsum
    have hM : misses V r {A,B,C} = E A ∪ E B ∪ E C := by simp [E,misses_eq_biUnion,union_assoc]
    have pair {X Y : Finset α} (hx : X ⊆ V) (hy : Y ⊆ V) (hc : X.card = k) (hd : distance X Y = 1) :
        (E X ∩ E Y).card = (V.card-k-1).choose r := by
      rw [show (E X ∩ E Y).card = _ from avoiding_pair_card _ hx hy,hc]; exact congrArg (fun t => (V.card-k-t).choose r) hd
    rw [pair hVA hVB ha (by omega),pair hVA hVC ha (by omega)] at hsum
    simp only [E,card_powersetCard,card_sdiff_of_subset hVA,card_sdiff_of_subset hVB,card_sdiff_of_subset hVC,ha,hb,hC] at hsum
    rw [hM]; dsimp only [E]; omega
  · have hHE : heart V {A,B,C} = A ∩ B ∩ C := by ext; simp [heart]; grind
    rw [hHE] at hbase
    omega

/-- B.8. A 3-critical family cannot have four edges sharing a (k-1)-base,
so four edges contain a nonstar triple and give a further loss. -/
theorem four_edge_loss {V : Finset α} {S M : Family α} {k r : ℕ}
    (hM : Critical M 3) (hsM : S ⊆ M) (hV : ∀ A ∈ S, A ⊆ V)
    (hs : ∀ A ∈ S, A.card = k) (hS : 4 ≤ S.card) (hr : 3 ≤ r) (hroom : 3 ≤ V.card-k) :
    3*(V.card-k).choose r + (V.card-k-3).choose (r-3) ≤
      (misses V r S).card + 2*(V.card-k-1).choose r := by
  obtain ⟨A,ha,B,hb,hn⟩ := one_lt_card.mp (by omega : 2 ≤ S.card)
  let K := A ∩ B
  have hk : K.card < k := by
    have hh := card_sdiff_add_card_inter A B
    have hpos := distance_pos ((hs B hb).trans (hs A ha).symm) hn.symm
    change 0 < (A \ B).card at hpos
    have := hs A ha
    dsimp [K]; omega
  have hex : ∃ T ⊆ S, T.card = 3 ∧ (heart V T).card+1 < k := by
    by_contra! h
    have all (D) (hd : D ∈ S) (hneA : D ≠ A) (hneB : D ≠ B) : K ⊆ D ∧ K.card+1 = k := by
      have hcard := card_triple_eq_three_iff.mpr ⟨hn,hneA.symm,hneB.symm⟩
      have hT : ({A,B,D} : Family α) ⊆ S := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
      have hmin := h _ hT hcard
      have heq : heart V {A,B,D} = K ∩ D := by ext; simp [heart,K]; grind [hV A ha]
      rw [heq] at hmin
      have hsub : K ∩ D ⊆ K := inter_subset_left
      have hle := card_le_card hsub
      have hEq := eq_of_subset_of_card_le hsub (by omega)
      exact ⟨hEq ▸ inter_subset_right,by omega⟩
    have hAB : {A,B} ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
    obtain ⟨D,hD⟩ := sdiff_nonempty_of_card_lt_card (show ({A,B} : Family α).card < S.card by rw [card_pair hn]; omega)
    obtain ⟨hDS,hnD⟩ := mem_sdiff.mp hD
    simp only [mem_insert,mem_singleton,not_or] at hnD
    have hsmall := hM.at_most_three_on_base (X := K) hsM (fun E hE => by
      by_cases hEA : E = A
      · exact hEA ▸ inter_subset_left
      by_cases hEB : E = B
      · exact hEB ▸ inter_subset_right
      exact (all E hE hEA hEB).1) hs (all D hDS hnD.1 hnD.2).2
    omega
  obtain ⟨T,ht,hcard,hnstar⟩ := hex
  obtain ⟨D,hD⟩ := sdiff_nonempty_of_card_lt_card (show T.card < S.card by omega)
  obtain ⟨hDS,hDT⟩ := mem_sdiff.mp hD
  have hV' (E) (hE : E ∈ T) := hV E (ht hE)
  have hs' (E) (hE : E ∈ T) := hs E (ht hE)
  have ht₃ := nonstar_triple hV' hs' hcard hr hnstar
  have hnew := new_edge_increase hs' hV' hDT (hs D hDS) (hV D hDS) hcard.le hroom hr
  have hle := card_le_card (misses_mono (V := V) (r := r) (insert_subset hDS ht))
  omega

end Tau4Covering
