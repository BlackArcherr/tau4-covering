module

public import Tau4Covering.MissingPoints
public import Tau4Covering.LongBudget

/-! # The general first-point identities and loss bounds in §§2–4 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Lemma 2.1 with an arbitrary prefix of length a. -/
theorem first_point_suffix {v r a x : ℕ} (rest : List ℕ) :
    (∑ j ∈ range (x-a), boxCount (v-(a+j+1)) r rest) =
      boxCount (v-a) (r+1) ((x-a)::rest) := by
  rw [box_succ]; apply sum_congr rfl; intro i _; congr 1; omega

/-- Lemma 3.3. In row j the chosen edge has at most bⱼ available points.
Summing the unused columns gives a lower bound for the slack. -/
theorem short_rows_loss (V : Finset α) (M : Family α) (xs : List α) {k : ℕ} (r : ℕ)
    (len : xs.length=k) (nd : xs.Nodup) (inV : xs.toFinset ⊆ V) (edge : xs.toFinset ∈ M)
    (rank : ∀ E ∈ M, E.card ≤ k) (ht : CoverAtLeast M 3) (room : 3*k ≤ V.card)
    (E : Fin xs.length → Finset α) (b : Fin xs.length → ℕ)
    (chosen : ∀ j, E j ∈ away M xs[j.val])
    (size : ∀ j, ((E j) ∩ rowGround V xs j).card ≤ b j) (cap : ∀ j, b j ≤ k) :
    (coversOf V (r+1) M).card +
      (∑ j, boxCount (V.card-(j.val+1)-b j) r [k-b j,k]) ≤ boxCount V.card (r+1) [k,k,k] := by
  have partition := row_partition V M xs r nd inV
  have no : ¬(xs.toFinset ∩ (V \ xs.toFinset)).Nonempty := by simp
  rw [no_covers_of_empty_inter edge no,card_empty,Nat.add_zero] at partition
  have row (j : Fin xs.length) :
      (coversOf (rowGround V xs j) r (away M xs[j.val])).card+
        boxCount (V.card-(j.val+1)-b j) r [k-b j,k] ≤ boxCount (V.card-(j.val+1)) r [k,k] := by
    have cnt := rowGround_card nd inV j.isLt
    have c := cap j
    have h := cover_le_box_edge (rowGround V xs j) _ (E j) (chosen j) k (b j) 1 r
      (fun A h => rank A (mem_away.mp h).1) (coverAtLeast_away ht) (size j)
      (by have := j.isLt; omega)
    rw [cnt] at h
    change _ ≤ boxCount (V.card-(j.val+1)) r [b j,k] at h
    have e := box_split (V.card-(j.val+1)) r (b j) (k-b j) [k]
    rw [Nat.add_sub_of_le c] at e; omega
  have h := sum_le_sum (s := univ) (fun j _ => row j)
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun j => boxCount (V.card-(j+1)) r [k,k]),
    show range xs.length=range k from congrArg range len,← box_succ] at h
  rwa [partition]

/-- Lemma 3.4. Deleting the first point identifies each family counted on the
right of the manuscript's inequality with the corresponding row of (r−1)-sets. -/
theorem missed_edge_rows (V : Finset α) (M : Family α) {k : ℕ} (r : ℕ)
    (A B C : Finset α) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3) (room : 3*k ≤ V.card)
    (xs : List α) (nd : xs.Nodup) (sub : xs.toFinset ⊆ A \ (B ∪ C))
    (E P Q : Fin xs.length → Finset α) (hE : ∀ j, E j ∈ away M xs[j.val])
    (hP : ∀ j, P j ⊆ B \ (C ∪ E j)) (hQ : ∀ j, Q j ⊆ C \ E j) :
    (coversOf V (r+1) M).card +
      (∑ j : Fin xs.length, (coversOf (rowGround V xs j \ E j) r {P j,Q j}).card) ≤
      boxCount V.card (r+1) [k,k,k] := by
  let U := xs.toFinset
  have len : U.card=xs.length := List.toFinset_card_of_nodup nd
  have ua : U ⊆ A := sub.trans sdiff_subset
  have uv := ua.trans (supp A ha)
  have length := (card_le_card ua).trans_eq (rank A ha)
  have row (j : Fin xs.length) :
      (coversOf (rowGround V xs j) r (away M xs[j.val])).card+
        (coversOf (rowGround V xs j \ E j) r {P j,Q j}).card ≤
        boxCount (V.card-(j.val+1)) r [k,k] := by
    let W := rowGround V xs j
    have uU : xs[j.val] ∈ U := List.mem_toFinset.mpr (List.getElem_mem ..)
    have pre (z) (h : z ∈ (xs.take (j.val+1)).toFinset) : z ∈ U :=
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))
    have noBC := (mem_sdiff.mp (sub uU)).2
    have cnt := rowGround_card nd uv j.isLt
    have inc : B ⊆ W := fun z hz => mem_sdiff.mpr ⟨supp B hb hz,fun h => (mem_sdiff.mp (sub (pre z h))).2 (mem_union_left _ hz)⟩
    have hh := bonus_row W _ B C (E j) (P j) (Q j) r (coverAtLeast_away ht)
      (fun D h => (rank _ (mem_away.mp h).1).le)
      (mem_away.mpr ⟨hb,fun h => noBC (mem_union_left _ h)⟩)
      (mem_away.mpr ⟨hc,fun h => noBC (mem_union_right _ h)⟩) (hE j)
      ((hP j).trans sdiff_subset) (((hP j).trans sdiff_subset).trans inc)
      ((hQ j).trans sdiff_subset) (disjoint_left.mpr (fun z hz hc => (mem_sdiff.mp (hP j hz)).2 (mem_union_left _ hc)))
      (by change 2*k ≤ (rowGround V xs j).card; rw [cnt]; have := j.isLt; omega)
    rwa [cnt] at hh
  have partition := row_partition V M xs r nd uv
  have sum := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range (fun i => boxCount (V.card-(i+1)) r [k,k])] at sum
  have small : (A ∩ (V \ U)).card ≤ k-xs.length := by
    have he : A ∩ (V \ U)=A \ U := by ext; simp; grind [supp A ha]
    rw [he,card_sdiff_of_subset ua,rank _ ha,len]
  have hw := card_sdiff_of_subset uv
  rw [len] at hw
  have tail := cover_le_box_edge (V \ U) M A ha k (k-xs.length) 2 (r+1) (fun E h => (rank E h).le) ht small (by omega)
  simp only [List.replicate_succ,List.replicate_zero,hw] at tail
  have eq := box_split V.card (r+1) xs.length (k-xs.length) [k,k]
  rw [show xs.length+(k-xs.length)=k by omega,box_succ V.card r xs.length] at eq
  change _ = _ + (coversOf (V \ U) (r+1) M).card at partition
  omega

/-- Corollary 3.5 with one missed edge and three prescribed subblocks. -/
theorem three_missed_blocks (V : Finset α) (M : Family α) {k : ℕ} (r : ℕ)
    (A B C E X Y Z : Finset α) (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) (he : E ∈ M)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3) (room : 3*k ≤ V.card)
    (hx : X ⊆ A \ (B ∪ C ∪ E)) (hy : Y ⊆ B \ (C ∪ E)) (hz : Z ⊆ C \ E) :
    (coversOf V (r+1) M).card + boxCount (V.card-k) (r+1) [X.card,Y.card,Z.card] ≤
      boxCount V.card (r+1) [k,k,k] := by
  let xs := X.toList
  have eq : xs.toFinset=X := toList_toFinset _
  have sub : X ⊆ A \ (B ∪ C) := fun z h => mem_sdiff.mpr ⟨(mem_sdiff.mp (hx h)).1,
    fun hbc => (mem_sdiff.mp (hx h)).2 (mem_union_left _ hbc)⟩
  have eX : Disjoint X E := disjoint_left.mpr (fun z h he => (mem_sdiff.mp (hx h)).2 (mem_union_right _ he))
  have yC : Disjoint Y C := disjoint_left.mpr (fun z h hc => (mem_sdiff.mp (hy h)).2 (mem_union_left _ hc))
  have pair : Disjoint Y Z := yC.mono_right (hz.trans sdiff_subset)
  have uv : xs.toFinset ⊆ V := eq ▸ sub.trans (sdiff_subset.trans (supp A ha))
  have point (j : Fin xs.length) : xs[j.val] ∈ X := by
    have h : xs[j.val] ∈ xs.toFinset := List.mem_toFinset.mpr (List.getElem_mem ..)
    simpa only [eq] using h
  have h := missed_edge_rows V M r A B C ha hb hc rank supp ht room xs (nodup_toList _) (by simpa only [eq] using sub : xs.toFinset ⊆ A \ (B ∪ C))
    (fun _ => E) (fun _ => Y) (fun _ => Z) (fun j => mem_away.mpr ⟨he,disjoint_left.mp eX (point j)⟩) (fun _ => hy) (fun _ => hz)
  have row (j : Fin xs.length) :
      (coversOf (rowGround V xs j \ E) r {Y,Z}).card = boxCount (V.card-k-(j.val+1)) r [Y.card,Z.card] := by
    let W := rowGround V xs j
    have pre (z) (h : z ∈ (xs.take (j.val+1)).toFinset) : z ∈ X := eq ▸
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))
    have ew : E ⊆ W := fun z h => mem_sdiff.mpr ⟨supp _ he h,fun hh => disjoint_left.mp eX (pre _ hh) h⟩
    have yw : Y ⊆ W \ E := by
      intro z h; obtain ⟨b,abs⟩ := mem_sdiff.mp (hy h)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨supp _ hb b,fun hh => (mem_sdiff.mp (sub (pre _ hh))).2 (mem_union_left _ b)⟩,
        fun hh => abs (mem_union_right _ hh)⟩
    have zw : Z ⊆ W \ E := by
      intro z h; obtain ⟨c,abs⟩ := mem_sdiff.mp (hz h)
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨supp _ hc c,fun hh => (mem_sdiff.mp (sub (pre _ hh))).2 (mem_union_right _ c)⟩,abs⟩
    have cnt := card_disjoint_blocks (W \ E) [Y,Z] r (by simpa using And.intro yw zw) (by simpa using pair)
    rw [card_sdiff_of_subset ew,rank _ he,show W.card=_ from rowGround_card (nodup_toList _) uv j.isLt,
      show V.card-(j.val+1)-k=V.card-k-(j.val+1) by omega] at cnt
    simpa using cnt
  have sums := sum_congr (s₁ := (univ : Finset (Fin xs.length))) rfl (fun j _ => row j)
  rw [Fin.sum_univ_eq_sum_range (fun i => boxCount (V.card-k-(i+1)) r [Y.card,Z.card]),
    show range xs.length=range X.card from congrArg range (length_toList _),← box_succ] at sums
  omega

/-- Lemma 4.1, the exact telescoping cost of the three deleted block points. -/
theorem three_block_exact {N k : ℕ} (hk : 3 ≤ k) :
    boxCount N (k-1) [k,k,k] = boxCount N (k-1) [k-1,k-1,k-1] +
      boxCount (N-k) (k-2) [k-1,k-1]+boxCount (N-k) (k-2) [k,k-1]+pointLoss (N-k) k := by
  let d := k-1
  have step (a b : ℕ) := box_add_point N (k-2) d [a,b]
  have h (a b) : boxCount N d [k,a,b]=boxCount N d [d,a,b]+boxCount (N-k) (k-2) [a,b] := by
    simpa only [show k-2+1=d by dsimp [d]; omega,show d+1=k by dsimp [d]; omega,
      show N-d-1=N-k by dsimp [d]; omega] using step a b
  have e₁ := box_perm (List.Perm.swap d k [k]) d N
  have e₂ := box_comm_three N d d d k
  have e₃ := box_perm (List.Perm.swap k d []) (k-2) (N-k)
  have a := h k k; have b := h d k; have c := h d d
  change boxCount N d [k,k,k] = boxCount N d [d,d,d]+boxCount (N-k) (k-2) [d,d]+boxCount (N-k) (k-2) [k,d]+boxCount (N-k) (k-2) [k,k]
  omega

end Tau4Covering
