module

public import Tau4Covering.Loss
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Lower shadows of complements and the size of the core -/

@[expose] public section

namespace Tau4Covering

open Finset
open Finset.Colex
open scoped Classical FinsetFamily

variable {α : Type*} [DecidableEq α]

/-- All r-sets contained in a member of F. -/
def lowerLayer (r : ℕ) (F : Family α) : Family α := F.biUnion (fun D => D.powersetCard r)

@[simp] theorem mem_lowerLayer {r : ℕ} {F : Family α} {P : Finset α} :
    P ∈ lowerLayer r F ↔ P.card = r ∧ ∃ D ∈ F, P ⊆ D := by
  simp only [lowerLayer, mem_biUnion, mem_powersetCard]
  grind

/-- The non-transversals are the lower shadow of the complementary family. -/
theorem misses_eq_lowerLayer (V : Finset α) (r : ℕ) (F : Family α) :
    misses V r F = lowerLayer r (F.image (V \ ·)) := by
  ext P
  simp only [misses_eq_biUnion, mem_biUnion, mem_powersetCard, mem_lowerLayer, mem_image]
  grind

theorem lowerLayer_eq_iterate {F : Family α} {r d : ℕ} (h : r ≤ d)
    (hs : (F : Set (Finset α)).Sized d) : lowerLayer r F = shadow^[d-r] F := by
  ext P
  simp only [mem_lowerLayer, mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨hp, D, hd, hpD⟩
    exact ⟨D, hd, hpD, by rw [hs hd, hp]; omega⟩
  · rintro ⟨D, hd, hpD, hcard⟩
    exact ⟨by have := hs hd; omega, D, hd, hpD⟩

theorem exists_colex_size {n d m : ℕ} (h : m ≤ n.choose d) :
    ∃ C : Family (Fin n), C.card = m ∧ IsInitSeg C d := by
  induction m with
  | zero => exact ⟨∅, rfl, isInitSeg_empty⟩
  | succ m ih =>
    obtain ⟨C, hc, hi⟩ := ih (by omega)
    let L := (univ : Finset (Fin n)).powersetCard d
    have hsub : C ⊆ L := fun A ha => mem_powersetCard.mpr ⟨subset_univ A, hi.1 ha⟩
    have hL : L.card = n.choose d := by simp [L]
    have hn : (L \ C).Nonempty := by
      exact sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨A, ha, hmin⟩ := exists_min_image (L \ C) toColex hn
    obtain ⟨haL, haC⟩ := mem_sdiff.mp ha
    have hAc := (mem_powersetCard.mp haL).2
    refine ⟨insert A C, by rw [card_insert_of_notMem haC, hc], ?_, ?_⟩
    · intro B hb
      rcases mem_insert.mp hb with rfl | hh
      · exact hAc
      · exact hi.1 hh
    · intro B D hb hh
      rcases mem_insert.mp hb with rfl | hb
      · by_contra hnD
        have hDC : D ∉ C := fun h => hnD (mem_insert_of_mem h)
        have hDL : D ∈ L := mem_powersetCard.mpr ⟨subset_univ _, hh.2⟩
        exact (not_lt_of_ge (hmin D (mem_sdiff.mpr ⟨hDL,hDC⟩))) hh.1
      · exact mem_insert_of_mem (hi.2 hb hh)

/-- The initial segment of the same size has no more r-subsets than F. -/
theorem colex_minimizes_layer {n d r : ℕ} {C F : Family (Fin n)} (hr : r ≤ d)
    (hs : (F : Set (Finset (Fin n))).Sized d) (hc : C.card ≤ F.card) (hi : IsInitSeg C d) :
    (lowerLayer r C).card ≤ (lowerLayer r F).card := by
  rw [lowerLayer_eq_iterate hr hi.1, lowerLayer_eq_iterate hr hs]
  exact iterated_kk hs hc hi

/-- Rank-to-rank double counting on an arbitrary finite ground set. -/
theorem layer_density (V : Finset α) (F : Family α) {d r : ℕ} (hr : r ≤ d)
    (hF : F ⊆ V.powersetCard d) :
    F.card * d.choose r ≤ (lowerLayer r F).card * (V.card-r).choose (d-r) := by
  classical
  apply card_mul_le_card_mul (· ⊇ ·)
  · intro A hA
    have hsize := (mem_powersetCard.mp (hF hA)).2
    have heq : (lowerLayer r F).bipartiteAbove (· ⊇ ·) A = A.powersetCard r := by
      ext P
      simp only [mem_bipartiteAbove, mem_lowerLayer, mem_powersetCard]
      grind
    rw [heq, card_powersetCard, hsize]
  · intro P hp
    obtain ⟨hpc, A, ha, hPA⟩ := mem_lowerLayer.mp hp
    have hPV := hPA.trans (mem_powersetCard.mp (hF ha)).1
    have hh : F.bipartiteBelow (· ⊇ ·) P ⊆ (V.powersetCard d).filter (P ⊆ ·) := by
      intro A h
      obtain ⟨hA,hP⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hF hA,hP⟩
    have h := card_le_card hh
    rwa [card_filter_powersetCard_subset _ _ _ hPV (hpc.trans_le hr), hpc] at h

theorem density_growth (V : Finset α) (F : Family α) {d r : ℕ} (hr : r ≤ d)
    (hV : V.card ≤ d+r) (hF : F ⊆ V.powersetCard d) :
    F.card ≤ (lowerLayer r F).card := by
  have h := layer_density V F hr hF
  have hcomp := Nat.choose_le_choose (d-r) (show V.card-r ≤ d by omega)
  rw [Nat.choose_symm hr] at hcomp
  exact Nat.le_of_mul_le_mul_right (h.trans (Nat.mul_le_mul_left _ hcomp)) (Nat.choose_pos hr)

/-- Puncture the family at an element. -/
def link (F : Family α) (x : α) : Family α :=
  (F.filter (x ∈ ·)).image (fun A => A.erase x)

theorem mem_link_iff {F : Family α} {x : α} {A : Finset α} :
    A ∈ link F x ↔ x ∉ A ∧ insert x A ∈ F := by
  simp only [link, mem_image, mem_filter]
  constructor
  · rintro ⟨B, ⟨hb, hx⟩, rfl⟩
    exact ⟨by simp, by rwa [insert_erase hx]⟩
  · rintro ⟨hx, h⟩
    exact ⟨_, ⟨h, mem_insert_self ..⟩, erase_insert hx⟩

theorem card_away_add_link (F : Family α) (x : α) :
    (away F x).card + (link F x).card = F.card := by
  have heq : (link F x).image (insert x) = F.filter (x ∈ ·) := by
    ext A; simp only [mem_image, mem_link_iff, mem_filter]
    constructor
    · rintro ⟨P, ⟨_,hh⟩,rfl⟩
      exact ⟨hh,mem_insert_self ..⟩
    · rintro ⟨ha,hx⟩
      exact ⟨A.erase x, ⟨by simp, by rwa [insert_erase hx]⟩, insert_erase hx⟩
  have hcard := insert_image_card (S := link F x) (x := x) (fun _ h => (mem_link_iff.mp h).1)
  rw [heq] at hcard
  rw [← hcard, away]
  rw [Nat.add_comm]; exact card_filter_add_card_filter_not _

theorem layer_split {F : Family α} {x : α} (r : ℕ) :
    (lowerLayer (r+1) (away F x)).card + (lowerLayer r (link F x)).card ≤
      (lowerLayer (r+1) F).card := by
  have ha : lowerLayer (r+1) (away F x) ⊆ away (lowerLayer (r+1) F) x := by
    intro P hp
    obtain ⟨hc,A,hA,hPA⟩ := mem_lowerLayer.mp hp
    exact mem_away.mpr ⟨mem_lowerLayer.mpr ⟨hc,A,(mem_away.mp hA).1,hPA⟩, fun h => (mem_away.mp hA).2 (hPA h)⟩
  have hb : lowerLayer r (link F x) ⊆ link (lowerLayer (r+1) F) x := by
    intro P hp
    obtain ⟨hc,A,hA,hPA⟩ := mem_lowerLayer.mp hp
    obtain ⟨hn,hh⟩ := mem_link_iff.mp hA
    have hnP : x ∉ P := fun h => hn (hPA h)
    exact mem_link_iff.mpr ⟨hnP,mem_lowerLayer.mpr ⟨by rw [card_insert_of_notMem hnP,hc],
      insert x A,hh,insert_subset_insert _ hPA⟩⟩
  exact (Nat.add_le_add (card_le_card ha) (card_le_card hb)).trans_eq (card_away_add_link ..)

theorem split_support {V : Finset α} {F : Family α} {x : α} {d : ℕ}
    (hF : F ⊆ V.powersetCard d) :
    away F x ⊆ (V.erase x).powersetCard d ∧ link F x ⊆ (V.erase x).powersetCard (d-1) := by
  constructor
  · intro A h
    obtain ⟨ha,hx⟩ := mem_away.mp h
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp (hF ha)
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨hv,hx⟩,hc⟩
  · intro A h
    obtain ⟨hx,hh⟩ := mem_link_iff.mp h
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp (hF hh)
    rw [card_insert_of_notMem hx] at hc
    exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(subset_insert ..).trans hv,hx⟩,by omega⟩

theorem full_lower_layer {S : Finset α} {d r : ℕ} (h : r ≤ d) (hd : d ≤ S.card) :
    lowerLayer r (S.powersetCard d) = S.powersetCard r := by
  ext P
  simp only [mem_lowerLayer, mem_powersetCard]
  constructor
  · rintro ⟨hp,A,⟨hs,_⟩,hPA⟩; exact ⟨hPA.trans hs,hp⟩
  · rintro ⟨hs,hp⟩
    obtain ⟨A,hPA,hA,hc⟩ := exists_subsuperset_card_eq hs (hp.trans_le h) hd
    exact ⟨hp,A,⟨hA,hc⟩,hPA⟩

/-- Above a full initial ground S, adding d-sets cannot shrink the surplus
of r-subsets as long as the ambient size is at most d+r-1. -/
theorem shadow_surplus {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (S V : Finset α) (F : Family α) (hS : S ⊆ V) (hs : d ≤ S.card)
    (hV : V.card < d+r) (lo : S.powersetCard d ⊆ F) (hi : F ⊆ V.powersetCard d) :
    S.card.choose r + F.card ≤ (lowerLayer r F).card + S.card.choose d := by
  induction V using Finset.strongInductionOn generalizing F with
  | _ V ih =>
    by_cases he : S = V
    · subst V
      have hh := Finset.Subset.antisymm hi lo
      subst F
      rw [full_lower_layer hrd hs, card_powersetCard, card_powersetCard]
    · obtain ⟨x,hxV,hxS⟩ := (ssubset_iff_of_subset hS).mp (ssubset_of_subset_of_ne hS he)
      have hsV : S ⊆ V.erase x := subset_erase.mpr ⟨hS,hxS⟩
      have hlo : S.powersetCard d ⊆ away F x := by
        intro A ha
        exact mem_away.mpr ⟨lo ha,fun hh => hxS ((mem_powersetCard.mp ha).1 hh)⟩
      obtain ⟨hw,hlink⟩ := split_support (x := x) hi
      have hcard := card_erase_of_mem hxV
      have hprev := ih _ (erase_ssubset hxV) _ hsV (by omega) hlo hw
      have hrest := density_growth (V.erase x) (link F x) (r := r-1) (d := d-1)
        (by omega) (by omega) hlink
      have hsplit := layer_split (F := F) (x := x) (r-1)
      rw [show r-1+1 = r by omega] at hsplit
      have hc := card_away_add_link F x
      omega

/-- At the last ground size d+r, the only layer which can lose surplus is
the one containing its last point. Its density has the exact ratio r/d. -/
theorem top_shadow_bound {d r : ℕ} (hr : 0 < r) (hrd : r ≤ d)
    (V : Finset α) (x : α) (hx : x ∈ V) (hV : V.card = d+r)
    (F : Family α) (lo : (V.erase x).powersetCard d ⊆ F) (hi : F ⊆ V.powersetCard d) :
    r*F.card + (d-r)*V.card.choose d ≤ d*(lowerLayer r F).card := by
  let W := V.erase x
  have hw : W.card = d+r-1 := by rw [show W.card = V.card-1 from card_erase_of_mem hx, hV]
  obtain ⟨ha,hl⟩ := split_support (x := x) hi
  have heq : away F x = W.powersetCard d := Finset.Subset.antisymm ha (fun _ h =>
    mem_away.mpr ⟨lo h,(subset_erase.mp (mem_powersetCard.mp h).1).2⟩)
  have hL := layer_density W (link F x) (r := r-1) (d := d-1) (by omega) hl
  have hW : W.card-(r-1) = d := by omega
  rw [hW, show d-1-(r-1) = d-r by omega, Nat.choose_symm hrd] at hL
  have hrat := Nat.add_one_mul_choose_eq (d-1) (r-1)
  rw [show d-1+1 = d by omega, show r-1+1 = r by omega] at hrat
  have h' : r*(link F x).card ≤ d*(lowerLayer (r-1) (link F x)).card := by
    apply Nat.le_of_mul_le_mul_right (c := d.choose r) _ (Nat.choose_pos hrd)
    calc
      _ = (link F x).card * (d.choose r*r) := by ac_rfl
      _ = d*((link F x).card*(d-1).choose (r-1)) := by rw [← hrat]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left d hL
      _ = _ := by ac_rfl
  have hsplit := layer_split (F := F) (x := x) (r-1)
  have hcard := card_away_add_link F x
  rw [heq, card_powersetCard] at hcard
  rw [show r-1+1 = r by omega, heq, full_lower_layer hrd (by omega), card_powersetCard] at hsplit
  have sym : W.card.choose r = W.card.choose (d-1) := Nat.choose_symm_of_eq_add (by omega)
  have pas : V.card.choose d = W.card.choose r + W.card.choose d := by
    rw [sym, show V.card = W.card+1 by omega]
    convert Nat.choose_succ_succ' W.card (d-1) using 1 <;> rw [show d-1+1 = d by omega]
  have bal : d*W.card.choose d = r*W.card.choose r := by
    have hh := Nat.choose_succ_right_eq W.card (d-1)
    rw [show d-1+1 = d by omega, show W.card-(d-1) = r by omega] at hh
    rw [sym]; simpa [Nat.mul_comm] using hh
  have mul := Nat.mul_le_mul_left d hsplit
  rw [Nat.mul_add] at mul
  rw [← hcard, pas, Nat.mul_add, Nat.mul_add]
  have hx₁ := Nat.add_mul (d-r) r (W.card.choose r)
  have hx₂ := Nat.add_mul (d-r) r (W.card.choose d)
  rw [show d-r+r = d by omega] at hx₁ hx₂
  omega

end Tau4Covering
