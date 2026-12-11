module

public import Tau4Covering.LongCounts

/-! # The loss of a cluster with no common point in the large-ground range -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Empty common intersection forces a loss in each of the last q rows.
Taking q=k−L gives the full P2 sum in Lemma 5.1. -/
theorem empty_rows_loss (V : Finset α) (M : Family α) {k L q : ℕ} (hk : 2 ≤ k) (cut : L+q ≤ k)
    (hn : 3*k ≤ V.card) (rank : ∀ E ∈ M, E.card=k) (ht : CoverAtLeast M 3)
    (A : Finset α) (ha : A ∈ M) (hAV : A ⊆ V)
    (avoid : ∀ u ∈ A, ∃ E ∈ M, u ∉ E ∧ (E \ A).card ≤ L) :
    (coversOf V (k-1) M).card + (∑ j ∈ range q, boxCount (V.card-k-L) (k-2) [k-(L+q-(j+1)),k]) ≤ boxCount V.card (k-1) [k,k,k] := by
  let v := V.card-k
  let r := k-2
  have hr : r+1 = k-1 := by dsimp [r]; omega
  have hA := rank A ha
  obtain ⟨T,hT,h8⟩ := exists_subset_card_eq (s := A) (n := q) (by omega)
  let X := A \ T
  let V₀ := V \ X
  have xsub : X ⊆ V := sdiff_subset.trans hAV
  have xc : X.card=k-q := by rw [show X.card = _ from card_sdiff_of_subset hT,hA,h8]
  have v0c : V₀.card=v+q := by
    rw [show V₀.card = _ from card_sdiff_of_subset xsub,xc]; dsimp [v]; omega
  have tsub : T ⊆ V₀ := fun x hx => mem_sdiff.mpr ⟨hAV (hT hx), fun h => (mem_sdiff.mp h).2 hx⟩
  have ranks := fun E (h : E ∈ M) => (rank _ h).le
  have first := prefix_upper (V := V) (F := M) (r := r) X.toList (k := k) (t := 2)
    (nodup_toList _) (by simpa using xsub) ranks ht (by simp [xc]; omega)
  simp only [length_toList,toList_toFinset,xc,List.replicate_succ,List.replicate_zero] at first
  change _ ≤ boxCount V.card (r+1) [k-q,k,k]+(coversOf V₀ (r+1) M).card at first
  let xs := T.toList
  have hx : xs.toFinset = T := toList_toFinset _
  have len : xs.length = q := (length_toList _).trans h8
  have hs : xs.toFinset ⊆ V₀ := hx ▸ tsub
  have hd := nodup_toList T
  have row (j : Fin xs.length) :
      (coversOf (rowGround V₀ xs j) r (away M xs[j.val])).card +
        boxCount (v-L) r [k-(L+q-(j.val+1)),k] ≤ boxCount (v+q-(j+1)) r [k,k] := by
    let W := rowGround V₀ xs j
    let u := xs[j.val]
    let b : ℕ := L+q-(j.val+1)
    have jj := j.isLt
    have hu : u ∈ T := hx ▸ List.mem_toFinset.mpr (List.getElem_mem ..)
    have wc : W.card=v+q-(j+1) := (rowGround_card hd hs jj).trans (by rw [v0c])
    obtain ⟨E,he,hnu,near⟩ := avoid u (hT hu)
    have eh : E ∈ away M u := mem_away.mpr ⟨he,hnu⟩
    have pb : (xs.take (j+1)).toFinset ⊆ T := fun z hz => hx ▸
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
    have pc : (xs.take (j+1)).toFinset.card = j+1 := by
      rw [List.toFinset_card_of_nodup (hd.take (i := j+1)),List.length_take,Nat.min_eq_left (show j.val+1 ≤ xs.length by omega)]
    have sub : E ∩ W ⊆ (E \ A) ∪ (T \ (xs.take (j+1)).toFinset) := by
      intro z hz
      obtain ⟨hzE,hzW⟩ := mem_inter.mp hz
      obtain ⟨hzV,hzp⟩ := mem_sdiff.mp hzW
      have hh := (mem_sdiff.mp hzV).2
      by_cases hzA : z ∈ A
      · exact mem_union_right _ (mem_sdiff.mpr ⟨by by_contra ht; exact hh (mem_sdiff.mpr ⟨hzA,ht⟩),hzp⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hzE,hzA⟩)
    have hcard := (card_le_card sub).trans (card_union_le ..)
    rw [card_sdiff_of_subset pb,h8,pc] at hcard
    have eb : (E ∩ W).card ≤ b := by dsimp [b]; omega
    have room : b + 1*k ≤ W.card := by dsimp [b,v] at *; omega
    have hup := cover_le_box_edge W _ E eh k b 1 r (fun E h => ranks E (mem_away.mp h).1)
      (coverAtLeast_away ht) eb room
    have split := box_split W.card r b (k-b) [k]
    rw [show b+(k-b)=k by dsimp [b]; omega,show W.card-b=v-L by dsimp [b,v] at *; omega] at split
    have monot := box_mono_blocks (v-L) r (List.Forall₂.cons (show k-(L+q-(j.val+1)) ≤ k-b by rfl)
      (.cons (le_refl k) .nil))
    change _ ≤ boxCount W.card r [b,k] at hup
    rw [← wc]
    exact (Nat.add_le_add hup monot).trans_eq split.symm
  have partition := row_partition V₀ M xs r hd hs
  have no : ¬ (A ∩ (V₀ \ xs.toFinset)).Nonempty := by
    rw [hx]; rintro ⟨z,hz⟩
    obtain ⟨hA,hW⟩ := mem_inter.mp hz
    obtain ⟨hV,hT⟩ := mem_sdiff.mp hW
    exact (mem_sdiff.mp hV).2 (mem_sdiff.mpr ⟨hA,hT⟩)
  rw [no_covers_of_empty_inter ha no,card_empty] at partition
  have summed := sum_le_sum (s := univ) (fun j _ => row j)
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => boxCount (v-L) r [k-(L+q-(j+1)),k]),
    Fin.sum_univ_eq_sum_range (fun j => boxCount (v+q-(j+1)) r [k,k]),show range xs.length=range q from congrArg range len] at summed
  have heq := box_split V.card (r+1) (k-q) q [k,k]
  rw [show k-q+q=k by omega,show V.card-(k-q)=v+q by dsimp [v]; omega,
    box_succ (v+q) r q] at heq
  change _ + (∑ j ∈ range q, boxCount (v-L) r [k-(L+q-(j+1)),k]) ≤ _
  rw [← hr]; omega

/-- The eight-row specialization used in the main theorem. -/
theorem empty_heart_loss (V : Finset α) (M : Family α) {k : ℕ} (hk : 1000 ≤ k)
    (hn : 12*k-1 ≤ V.card) (rank : ∀ E ∈ M, E.card=k) (ht : CoverAtLeast M 3)
    (A : Finset α) (ha : A ∈ M) (hAV : A ⊆ V)
    (avoid : ∀ u ∈ A, ∃ E ∈ M, u ∉ E ∧ (E \ A).card ≤ 4) :
    (coversOf V (k-1) M).card + 3*pointLoss (V.card-k) k ≤ boxCount V.card (k-1) [k,k,k] := by
  let v := V.card-k
  let r := k-2
  have loss := empty_rows_loss V M (L := 4) (q := 8) (by omega) (by omega) (by omega) rank ht A ha hAV avoid
  have num := short_rows_price (v := v) hk (by dsimp [v]; omega)
  change 3*pointLoss v k ≤ 8*boxCount (v-4) r [k-11,k] at num
  have mono := sum_le_sum (s := range 8) (fun j hj => box_mono_blocks (v-4) r
    (.cons (show k-11 ≤ k-(4+8-(j+1)) by omega) (.cons (le_refl k) .nil)))
  rw [sum_const_nat (fun _ _ => rfl),card_range] at mono
  change _ + (∑ j ∈ range 8, boxCount (v-4) r [k-(4+8-(j+1)),k]) ≤ _ at loss
  change _ + 3*pointLoss v k ≤ _
  omega

end Tau4Covering
