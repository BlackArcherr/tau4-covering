module

public import Tau4Covering.BoxCount
public import Mathlib.Algebra.BigOperators.Fin

/-! # The loss from a shortened second row (Lemma 3.3) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Splitting a disjoint block into an initial part and the remaining points. -/
theorem box_split (v r a b : ℕ) (ms : List ℕ) :
    boxCount v r ((a+b)::ms) = boxCount v r (a::ms) + boxCount (v-a) r (b::ms) := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [box_succ, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i hi
    congr 1; omega

/-- Lemma U with the available part of the specified first edge bounded separately. -/
theorem cover_le_box_edge (V : Finset α) (F : Family α) (A : Finset α) (hA : A ∈ F)
    (k a t r : ℕ) (rank : ∀ E ∈ F, E.card ≤ k) (hc : CoverAtLeast F (t+1))
    (hsmall : (A ∩ V).card ≤ a) (room : a + t*k ≤ V.card) :
    (coversOf V r F).card ≤ boxCount V.card r (a :: List.replicate t k) := by
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (s := V) (n := a) (by omega)
  obtain ⟨Gs,hG,hd,hs⟩ := exists_disjoint_blocks (V \ B) t k (by rw [card_sdiff_of_subset hB,hb]; omega)
  have length : (Gs.map Finset.card) = List.replicate t k := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simpa using hG,fun z hz => by obtain ⟨G,he,rfl⟩ := List.mem_map.mp hz; exact (hs _ he).2⟩
  have sub (G) (hg : G ∈ Gs) := (hs G hg).1.trans sdiff_subset
  have dis (G) (hg : G ∈ Gs) : Disjoint B G := disjoint_sdiff.mono_right (hs G hg).1
  have hh := compare_first_edge k t Gs.toFinset (fun V' W' F' r' hVW hF ht hGs =>
    lemmaU V' W' F' Gs k r' hVW hF (by rwa [hG]) (fun E he => ⟨hGs E (List.mem_toFinset.mpr he),(hs E he).2⟩) hd)
    F A hA rank hc B V V r rfl (hb.symm ▸ hsmall) hB
    (fun E he => sub E (List.mem_toFinset.mp he)) (fun E he => dis E (List.mem_toFinset.mp he))
  have eq := card_disjoint_blocks V (B::Gs) r (by simpa using And.intro hB sub) (List.pairwise_cons.mpr ⟨dis,hd⟩)
  simp only [List.toFinset_cons,List.map_cons,hb,length] at eq
  exact hh.trans_eq eq

/-- The j-th row is the ground remaining after deleting the prefix through j. -/
def rowGround (V : Finset α) (xs : List α) (j : ℕ) := V \ (xs.take (j+1)).toFinset

theorem rowGround_card {V : Finset α} {xs : List α} (hn : xs.Nodup) (hs : xs.toFinset ⊆ V)
    {j : ℕ} (hj : j < xs.length) : (rowGround V xs j).card = V.card-(j+1) := by
  have sub : (xs.take (j+1)).toFinset ⊆ V := fun x hx => hs (List.mem_toFinset.mpr
    (List.mem_of_mem_take (List.mem_toFinset.mp hx)))
  simp [rowGround,card_sdiff_of_subset sub,List.toFinset_card_of_nodup (hn.take (i := j+1)),Nat.min_eq_left (show j+1 ≤ xs.length by omega)]

/-- The exact partition at the first chosen point of a prescribed prefix.
The terminal summand counts the covers missing the entire prefix. -/
theorem row_partition (V : Finset α) (F : Family α) (xs : List α) (r : ℕ)
    (hn : xs.Nodup) (hs : xs.toFinset ⊆ V) :
    (coversOf V (r+1) F).card =
      (∑ j : Fin xs.length, (coversOf (rowGround V xs j) r (away F xs[j.val])).card) +
        (coversOf (V \ xs.toFinset) (r+1) F).card := by
  induction xs generalizing V with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ V := hs (by simp)
    have htail : xs.toFinset ⊆ V.erase x := subset_erase.mpr
      ⟨(show xs.toFinset ⊆ (x::xs).toFinset by simp).trans hs,by simpa using (List.nodup_cons.mp hn).1⟩
    rw [card_coversOf_succ hx, ih (V.erase x) (List.nodup_cons.mp hn).2 htail]
    have hsum := Fin.sum_univ_succ (n := xs.length) (fun j : Fin (xs.length+1) =>
      (coversOf (rowGround V (x::xs) j) r (away F ((x::xs)[j.val]'j.isLt))).card)
    simp only [List.length_cons] at ⊢
    rw [hsum]
    have hzero : rowGround V (x::xs) 0 = V.erase x := by ext; simp [rowGround,and_comm]
    have hrow (j : Fin xs.length) : rowGround V (x::xs) j.succ = rowGround (V.erase x) xs j := by
      ext z; simp [rowGround,Fin.val_succ,List.take_succ_cons]; tauto
    have hend : V \ (x::xs).toFinset = (V.erase x) \ xs.toFinset := by ext; simp; tauto
    simp only [Fin.val_zero,hzero,List.getElem_cons_zero,hend]
    simp only [Fin.val_succ,List.getElem_cons_succ] at *
    simp_rw [hrow]
    omega

/-- For every first hit, use Lemma U on the remaining edges. -/
theorem prefix_upper {V : Finset α} {F : Family α} (xs : List α) {k t r : ℕ}
    (hn : xs.Nodup) (hs : xs.toFinset ⊆ V) (rank : ∀ E ∈ F, E.card ≤ k)
    (ht : CoverAtLeast F (t+1)) (hroom : xs.length+t*k ≤ V.card) :
    (coversOf V (r+1) F).card ≤ boxCount V.card (r+1) (xs.length :: List.replicate t k) +
      (coversOf (V \ xs.toFinset) (r+1) F).card := by
  rw [row_partition V F xs r hn hs,box_succ,← Fin.sum_univ_eq_sum_range]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro j _
  let W := rowGround V xs j
  have hw : W.card = V.card-(j+1) := rowGround_card hn hs j.isLt
  have hh := exists_disjoint_blocks W t k (by have := j.isLt; omega)
  obtain ⟨B,hB,hd,hsub⟩ := hh
  have hmap : B.map Finset.card = List.replicate t k := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simpa using hB,fun z hz => by obtain ⟨E,he,rfl⟩ := List.mem_map.mp hz; exact (hsub _ he).2⟩
  have hu := lemmaU W W (away F xs[j.val]) B k r rfl (fun E h => rank E (mem_away.mp h).1)
    (hB.symm ▸ coverAtLeast_away ht) hsub hd
  rw [card_disjoint_blocks W B r (fun E h => (hsub E h).1) hd,hmap,hw] at hu
  exact hu

end Tau4Covering
