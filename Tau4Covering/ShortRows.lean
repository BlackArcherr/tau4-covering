module

public import Tau4Covering.BoxBranching

/-! # The loss from overlap in two prescribed edges -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- A partially deleted distinguished edge can be used as the first block,
and a disjoint available part of another edge as the second block. -/
theorem two_edge_upper (V : Finset α) (M : Family α) (A B : Finset α) {k : ℕ} (r : ℕ)
    (hA : A ∈ M) (hB : B ∈ M) (hk : ∀ E ∈ M, E.card ≤ k) (ht : CoverAtLeast M 3)
    (hd : Disjoint (A ∩ V) (B ∩ V)) (hn : (A ∩ V).card + (B ∩ V).card + k ≤ V.card) :
    (coversOf V r M).card ≤ boxCount V.card r [(A ∩ V).card,(B ∩ V).card,k] := by
  let X := A ∩ V
  let Y := B ∩ V
  cases r with
  | zero =>
    have h : coversOf V 0 M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hp; obtain ⟨_,h0,hc⟩ := mem_coversOf.mp hp
      have := ht P hc; omega
    simp [h]
  | succ r =>
    let xs := X.toList
    have hh : xs.toFinset = X := toList_toFinset _
    have hl : xs.length = X.card := length_toList _
    have hXv : xs.toFinset ⊆ V := hh ▸ inter_subset_right
    have part := row_partition V M xs r (nodup_toList _) hXv
    have no : ¬ (A ∩ (V \ xs.toFinset)).Nonempty := by
      rw [hh]; simp only [X,nonempty_iff_ne_empty]; intro he
      apply he; ext z; simp
    rw [no_covers_of_empty_inter hA no,card_empty,Nat.add_zero] at part
    rw [part,box_succ,← hl,← Fin.sum_univ_eq_sum_range]
    simp only [Nat.add_zero]
    apply sum_le_sum
    intro j _
    let W := rowGround V xs (j : ℕ)
    have hw : W.card=V.card-(j+1) := rowGround_card (nodup_toList _) hXv j.isLt
    have hWv : W ⊆ V := sdiff_subset
    have hx : xs[j.val] ∈ X := hh ▸ List.mem_toFinset.mpr (List.getElem_mem ..)
    have hab : B ∈ away M xs[j.val] := mem_away.mpr ⟨hB,fun h => disjoint_left.mp hd hx
      (mem_inter.mpr ⟨h,(mem_inter.mp hx).2⟩)⟩
    have hsize : (B ∩ W).card ≤ Y.card :=
      card_le_card (inter_subset_inter_left hWv)
    have hroom : Y.card+1*k ≤ W.card := by have jj := j.isLt; change X.card+Y.card+k ≤ V.card at hn; omega
    have h := cover_le_box_edge W (away M xs[j.val]) B hab k Y.card 1 r
      (fun E he => hk E (mem_away.mp he).1) (coverAtLeast_away ht) hsize hroom
    rw [hw] at h; exact h

/-- Step 1 of Lemma 5.1. An intersection of size a forces at least the
three-block count with sizes k-a, a and k in the slack of Lemma U. -/
theorem intersection_loss (V : Finset α) (M : Family α) {k : ℕ} (r : ℕ)
    (A B : Finset α) (ha : A ∈ M) (hb : B ∈ M) (hAV : A ⊆ V) (hBV : B ⊆ V)
    (hk : ∀ E ∈ M, E.card=k) (ht : CoverAtLeast M 3) (hn : 3*k ≤ V.card) :
    (coversOf V (r+1) M).card + boxCount (V.card-k) (r+1) [k-(A∩B).card,(A∩B).card,k] ≤
      boxCount V.card (r+1) [k,k,k] := by
  let X := A ∩ B
  let a := X.card
  let s := k-a
  let W := V \ X
  have haK : a ≤ k := (card_le_card (inter_subset_left (s₁ := A) (s₂ := B))).trans_eq (hk _ ha)
  have vs : X ⊆ V := inter_subset_left.trans hAV
  have hW : W.card=V.card-a := card_sdiff_of_subset vs
  have eqA : A ∩ W = A \ B := by ext; simp [W,X]; grind
  have eqB : B ∩ W = B \ A := by ext; simp [W,X]; grind
  have hsa : (A ∩ W).card=s := by
    have h := card_sdiff_add_card_inter A B
    change (A \ B).card + a = A.card at h
    rw [eqA]; dsimp [s]; have := hk _ ha; omega
  have hsb : (B ∩ W).card=s := by
    have h := card_sdiff_add_card_inter B A
    rw [inter_comm B A,hk _ hb] at h
    change (B \ A).card+a=k at h
    rw [eqB]; dsimp [s]; omega
  have hdis : Disjoint (A ∩ W) (B ∩ W) := by
    rw [eqA,eqB]; apply disjoint_left.mpr; intro z hz h; exact (mem_sdiff.mp hz).2 (mem_sdiff.mp h).1
  have hrank := fun E (he : E ∈ M) => (hk E he).le
  have first := prefix_upper (V := V) (F := M) (r := r) X.toList (k := k) (t := 2)
    (nodup_toList _) (by simpa using vs) hrank ht (by simpa [length_toList] using (show a+2*k ≤ V.card by omega))
  simp only [length_toList,toList_toFinset,List.replicate_succ,List.replicate_zero] at first
  change _ ≤ boxCount V.card (r+1) [a,k,k]+(coversOf W (r+1) M).card at first
  have hsum : a+s=k := by dsimp [s]; omega
  have next := two_edge_upper W M A B (r+1) ha hb hrank ht hdis (by rw [hsa,hsb,hW]; omega)
  rw [hsa,hsb,hW] at next
  have spl := box_split V.card (r+1) a s [k,k]
  rw [hsum] at spl
  have hperm := box_perm (List.Perm.swap k s [k]) (r+1) (V.card-a)
  have hsplit := box_split (V.card-a) (r+1) s a [s,k]
  rw [show s+a=k by omega,show V.card-a-s=V.card-k by omega] at hsplit
  have hperm' := box_perm (List.Perm.swap a s [k]) (r+1) (V.card-k)
  change _ + boxCount (V.card-k) (r+1) [s,a,k] ≤ _
  omega

end Tau4Covering
