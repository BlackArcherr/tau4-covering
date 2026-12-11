module

public import Tau4Covering.LongCounts

/-! # Witnesses for missed edges in the two-stage count (Lemma 3.4) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Allow a row also to count sets missing E that hit P and Q. Sets hitting P
must also meet C, and the remaining true covers have a shortened edge B. -/
theorem bonus_row (W : Finset α) (H : Family α) (B C E P Q : Finset α) {k : ℕ} (r : ℕ)
    (ht : CoverAtLeast H 2) (rank : ∀ F ∈ H, F.card ≤ k) (hB : B ∈ H) (hC : C ∈ H) (hE : E ∈ H)
    (hPB : P ⊆ B) (hPW : P ⊆ W) (hQC : Q ⊆ C) (hPC : Disjoint P C) (room : 2*k ≤ W.card) :
    (coversOf W r H).card + (coversOf (W \ E) r {P,Q}).card ≤ boxCount W.card r [k,k] := by
  let G := coversOf (W \ E) r {P,Q}
  have dis : Disjoint (coversOf W r H) G := by
    apply disjoint_left.mpr
    intro D hh hg
    obtain ⟨x,hxD,hxE⟩ := (mem_coversOf.mp hh).2.2 E hE
    exact (mem_sdiff.mp ((mem_coversOf.mp hg).1 hxD)).2 hxE
  have sub : coversOf W r H ∪ G ⊆ coversOf W r {P,C ∩ W} ∪ coversOf (W \ P) r H := by
    intro D hh
    rcases mem_union.mp hh with h | h
    · obtain ⟨hDW,hDc,hcov⟩ := mem_coversOf.mp h
      by_cases hp : ∃ a ∈ D, a ∈ P
      · apply mem_union_left
        apply mem_coversOf.mpr
        refine ⟨hDW,hDc,?_⟩
        intro F hF; rcases mem_insert.mp hF with rfl | hF
        · exact hp
        · obtain rfl := mem_singleton.mp hF
          obtain ⟨a,ha,hC⟩ := hcov C hC
          exact ⟨a,ha,mem_inter.mpr ⟨hC,hDW ha⟩⟩
      · exact mem_union_right _ (mem_coversOf.mpr ⟨fun a ha => mem_sdiff.mpr ⟨hDW ha,fun hp' => hp ⟨a,ha,hp'⟩⟩,hDc,hcov⟩)
    · obtain ⟨hDW,hDc,hcov⟩ := mem_coversOf.mp h
      apply mem_union_left
      refine mem_coversOf.mpr ⟨hDW.trans sdiff_subset,hDc,?_⟩
      intro A hA
      rcases mem_insert.mp hA with rfl | hA
      · exact hcov _ (mem_insert_self ..)
      · obtain rfl := mem_singleton.mp hA
        obtain ⟨a,ha,hq⟩ := hcov Q (by simp)
        exact ⟨a,ha,mem_inter.mpr ⟨hQC hq,(mem_sdiff.mp (hDW ha)).1⟩⟩
  have upper := (card_le_card sub).trans (card_union_le ..)
  rw [card_union_of_disjoint dis] at upper
  have hfull := card_disjoint_blocks W [P,C ∩ W] r (by simpa using And.intro hPW (inter_subset_right (s₁ := C) (s₂ := W)))
    (by simpa using hPC.mono_right (inter_subset_left (s₁ := C) (s₂ := W)))
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil] at hfull
  have hhead : (C ∩ W).card ≤ k := (card_le_card inter_subset_left).trans (rank C hC)
  have he := box_mono_blocks W.card r (List.Forall₂.cons (le_refl P.card) (.cons hhead .nil))
  have small : (B ∩ (W \ P)).card ≤ k-P.card := by
    have hh := card_le_card (show B ∩ (W \ P) ⊆ B \ P by intro x hx; grind)
    rw [card_sdiff_of_subset hPB] at hh
    exact hh.trans (Nat.sub_le_sub_right (rank B hB) _)
  have hw := card_sdiff_of_subset hPW
  have pc := (card_le_card hPB).trans (rank B hB)
  have htail := cover_le_box_edge (W \ P) H B hB k (k-P.card) 1 r rank ht small (by omega)
  simp only [List.replicate_succ,List.replicate_zero,hw] at htail
  have spl := box_split W.card r P.card (k-P.card) [k]
  rw [Nat.add_sub_of_le pc] at spl
  change _ + G.card ≤ _
  omega

/-- The uniform missed-row bound before specifying the number of rows or
the cap on pairwise intersections (the Q estimate of Lemma 5.1). -/
theorem missing_rows_loss (V : Finset α) (M : Family α) {k q L : ℕ} (hk : 2 ≤ k) (hq : q ≤ k) (hn : 3*k ≤ V.card)
    (rank : ∀ E ∈ M, E.card = k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3)
    (A B C U : Finset α) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) (hBC : (B ∩ C).card ≤ L)
    (hU : U ⊆ A \ (B ∪ C)) (h8 : U.card=q)
    (witness : ∀ u ∈ U, ∃ E ∈ M, u ∉ E ∧ (B ∩ E).card ≤ L ∧ (C ∩ E).card ≤ L) :
    (coversOf V (k-1) M).card + (∑ j ∈ range q, boxCount (V.card-k-(j+1)) (k-2) [k-2*L,k-2*L]) ≤ boxCount V.card (k-1) [k,k,k] := by
  let xs := U.toList
  let r := k-2
  let v := V.card-k
  have hr : r+1=k-1 := by dsimp [r]; omega
  have hx : xs.toFinset=U := toList_toFinset _
  have len : xs.length=q := (length_toList _).trans h8
  have sub := hU.trans (sdiff_subset.trans (supp A ha))
  have sub' : xs.toFinset ⊆ V := hx ▸ sub
  have hd := nodup_toList U
  have ranks := fun E (he : E ∈ M) => (rank _ he).le
  have row (j : Fin xs.length) :
      (coversOf (rowGround V xs j) r (away M xs[j.val])).card +
        boxCount (v-(j+1)) r [k-2*L,k-2*L] ≤ boxCount (V.card-(j+1)) r [k,k] := by
    let W := rowGround V xs j
    let u := xs[j.val]
    have hu : u ∈ U := hx ▸ List.mem_toFinset.mpr (List.getElem_mem ..)
    have hwu : ∀ x ∈ (xs.take (j+1)).toFinset, x ∈ U := fun x h =>
      hx ▸ List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))
    have wc : W.card = V.card-(j+1) := rowGround_card hd sub' j.isLt
    have hasB : B ⊆ W := fun x hb' => mem_sdiff.mpr ⟨supp B hb hb',fun h =>
      (mem_sdiff.mp (hU (hwu x h))).2 (mem_union_left _ hb')⟩
    have hasC : C ⊆ W := fun x hc' => mem_sdiff.mpr ⟨supp C hc hc',fun h =>
      (mem_sdiff.mp (hU (hwu x h))).2 (mem_union_right _ hc')⟩
    obtain ⟨E,he,hnu,be,ce⟩ := witness _ hu
    let P := B \ (C ∪ E)
    let Q := C \ E
    have notBC := (mem_sdiff.mp (hU hu)).2
    have bH := mem_away.mpr ⟨hb,fun h => notBC (mem_union_left _ h)⟩
    have cH := mem_away.mpr ⟨hc,fun h => notBC (mem_union_right _ h)⟩
    have eH := mem_away.mpr ⟨he,hnu⟩
    have hP : P ⊆ W \ E := fun x h => mem_sdiff.mpr ⟨hasB (mem_sdiff.mp h).1,
      fun he => (mem_sdiff.mp h).2 (mem_union_right _ he)⟩
    have hQ : Q ⊆ W \ E := fun x h => mem_sdiff.mpr ⟨hasC (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
    have dC : Disjoint P C := disjoint_left.mpr fun _ h hC => (mem_sdiff.mp h).2 (mem_union_left _ hC)
    have hbonus := bonus_row W _ B C E P Q r (coverAtLeast_away ht) (fun E h => ranks E (mem_away.mp h).1)
      bH cH eH sdiff_subset (hP.trans sdiff_subset) sdiff_subset dC (by have := j.isLt; omega)
    have count := card_disjoint_blocks (W \ E) [P,Q] r (by simpa using And.intro hP hQ)
      (by simpa using dC.mono_right (sdiff_subset (s := C) (t := E)))
    simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil] at count
    have cP : k-2*L ≤ P.card := by
      have hh := card_sdiff_add_card_inter B (C ∪ E)
      rw [inter_union_distrib_left,rank _ hb] at hh
      have := card_union_le (B ∩ C) (B ∩ E)
      change k-2*L ≤ (B \ _).card; omega
    have cQ : k-2*L ≤ Q.card := by
      have hh := card_sdiff_add_card_inter C E
      rw [rank _ hc] at hh; dsimp [Q]; omega
    have cW := le_card_sdiff E W
    rw [rank _ he,wc] at cW
    have mono := (box_mono_ground (show v-(j+1) ≤ (W \ E).card by dsimp [v]; omega) r [k-2*L,k-2*L]).trans
      (box_mono_blocks _ _ (List.Forall₂.cons cP (.cons cQ .nil)))
    rw [count,wc] at hbonus
    change (coversOf W r (away M u)).card + _ ≤ _; omega
  have partition := row_partition V M xs r hd sub'
  have summed := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun j => boxCount (v-(j+1)) r [k-2*L,k-2*L]),
    Fin.sum_univ_eq_sum_range (fun j => boxCount (V.card-(j+1)) r [k,k]),
    show range xs.length=range q from congrArg range len] at summed
  have small : (A ∩ (V \ U)).card ≤ k-q := by
    have he : A ∩ (V \ U)=A \ U := by ext; simp; grind [supp A ha]
    rw [he,card_sdiff_of_subset (hU.trans sdiff_subset),rank _ ha,h8]
  have hw := card_sdiff_of_subset sub
  rw [h8] at hw
  have tail := cover_le_box_edge (V \ U) M A ha k (k-q) 2 (r+1) ranks ht small (by omega)
  simp only [List.replicate_succ,List.replicate_zero,hw] at tail
  have eq := box_split V.card (r+1) q (k-q) [k,k]
  rw [show q+(k-q)=k by omega,box_succ V.card r q] at eq
  rw [hx] at partition
  change _ + (∑ j ∈ range q, boxCount (v-(j+1)) r [k-2*L,k-2*L]) ≤ _
  rw [← hr]; omega

/-- The eight-row specialization used in the main theorem. -/
theorem eight_missing_loss (V : Finset α) (M : Family α) {k : ℕ} (hk : 1000 ≤ k) (hn : 12*k-1 ≤ V.card)
    (rank : ∀ E ∈ M, E.card = k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3)
    (A B C U : Finset α) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) (hBC : (B ∩ C).card ≤ 4)
    (hU : U ⊆ A \ (B ∪ C)) (h8 : U.card=8)
    (witness : ∀ u ∈ U, ∃ E ∈ M, u ∉ E ∧ (B ∩ E).card ≤ 4 ∧ (C ∩ E).card ≤ 4) :
    (coversOf V (k-1) M).card + 3*pointLoss (V.card-k) k ≤ boxCount V.card (k-1) [k,k,k] := by
  have loss := missing_rows_loss V M (L := 4) (q := 8) (by omega) (by omega) (by omega)
    rank supp ht A B C U ha hb hc hBC hU h8 witness
  have num := eight_rows_price (v := V.card-k) hk (by omega)
  simp only [Nat.reduceMul] at loss
  omega

end Tau4Covering
