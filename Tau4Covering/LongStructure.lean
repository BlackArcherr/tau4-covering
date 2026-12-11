module

public import Tau4Covering.LongBudget
public import Tau4Covering.MissingPoints
public import Tau4Covering.EmptyHeart
public import Tau4Covering.ThreeClusters
public import Tau4Covering.PartitionCases

/-! # Three large disjoint parts in the unbounded range (Lemma 5.1) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

structure ThreeParts (V : Finset α) (M : Family α) (k : ℕ) where
  groups : Finset (Family α)
  count : groups.card = 3
  union_eq : groups.biUnion id = M
  nonempty : ∀ S ∈ groups, S.Nonempty
  large : ∀ S ∈ groups, k-15 ≤ (heart V S).card
  disjoint : (groups : Set (Family α)).PairwiseDisjoint (heart V)

private theorem dist_triangle (A B C : Finset α) : distance A C ≤ distance A B+distance B C := by
  have sub : C \ A ⊆ (B \ A) ∪ (C \ B) := by intro x hx; grind
  exact (card_le_card sub).trans (card_union_le ..)

private theorem linked_diameter {S : Family α} {L : ℕ} (hl : Linked L S) {k : ℕ} (hk : 3*L < k)
    (rank : ∀ E ∈ S, E.card=k)
    (pair : ∀ A ∈ S, ∀ B ∈ S, (A ∩ B).card ≤ L ∨ distance A B ≤ L) :
    ∀ A ∈ S, ∀ B ∈ S, distance A B ≤ L := by
  induction hl with
  | singleton E => simp [distance]
  | @grow S A B old fresh hB near ih =>
    have prev := ih (fun E he => rank E (mem_insert_of_mem he))
      (fun E he D hd => pair E (mem_insert_of_mem he) D (mem_insert_of_mem hd))
    have step {C} (hC : C ∈ S) : distance A C ≤ L := by
      have hh := dist_triangle A B C
      have part := card_sdiff_add_card_inter C A
      rw [inter_comm C A,rank C (mem_insert_of_mem hC)] at part
      change distance A C + (A ∩ C).card = k at part
      have e : distance A B = (B \ A).card := rfl
      have hbc := prev B hB C hC
      rcases pair A (mem_insert_self ..) C (mem_insert_of_mem hC) with h | h <;> omega
    intro E he D hd
    rcases mem_insert.mp he with he | he <;> rcases mem_insert.mp hd with hd | hd
    · rw [he,hd]; simp [distance]
    · rw [he]; exact step hd
    · rw [hd,distance_symm ((rank _ (mem_insert_of_mem he)).trans (rank _ (mem_insert_self ..)).symm)]
      exact step he
    · exact prev _ he _ hd

private theorem lost_union (A B C : Finset α) :
    A.card ≤ (A \ (B ∪ C)).card + (A ∩ B).card + (A ∩ C).card := by
  have h := card_sdiff_add_card_inter A (B ∪ C)
  rw [inter_union_distrib_left] at h
  have := card_union_le (A ∩ B) (A ∩ C); omega

/-- The full structural conclusion, including separation between classes. -/
structure CorePartition (V : Finset α) (M : Family α) (k L q : ℕ) where
  groups : Finset (Family α)
  count : groups.card=3
  union_eq : groups.biUnion id=M
  nonempty : ∀ S ∈ groups, S.Nonempty
  large : ∀ S ∈ groups, k-(2*L+q-1) ≤ (heart V S).card
  disjoint : (groups : Set (Family α)).PairwiseDisjoint (heart V)
  edgeDisjoint : (groups : Set (Family α)).PairwiseDisjoint id
  separated : ∀ S ∈ groups, ∀ T ∈ groups, S ≠ T → ∀ A ∈ S, ∀ B ∈ T, (A ∩ B).card ≤ L

private theorem partition_with_budget (V : Finset α) (M : Family α) {k L q budget : ℕ}
    (hk : 2 ≤ k) (hq : 0 < q) (hcut : 3*L+q ≤ k) (hn : 3*k ≤ V.card)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3)
    (room : boxCount V.card (k-1) [k,k,k] < (coversOf V (k-1) M).card+budget)
    (price : ∀ a, L+1 ≤ a → a+L+1 ≤ k → budget ≤ boxCount (V.card-k) (k-1) [k-a,a,k])
    (empty : ∀ A ∈ M, (∀ u ∈ A, ∃ E ∈ M, u ∉ E ∧ (E \ A).card ≤ L) →
      (coversOf V (k-1) M).card+budget ≤ boxCount V.card (k-1) [k,k,k])
    (missing : budget ≤ ∑ j ∈ range q, boxCount (V.card-k-(j+1)) (k-2) [k-2*L,k-2*L]) :
    Nonempty (CorePartition V M k L q) := by
  have gap (A) (ha : A ∈ M) (B) (hb : B ∈ M) : (A ∩ B).card ≤ L ∨ distance A B ≤ L := by
    by_contra! h
    obtain ⟨hl,hd⟩ := h
    have hh := intersection_loss V M (k-2) A B ha hb (supp A ha) (supp B hb) rank ht (by omega)
    rw [show k-2+1=k-1 by omega] at hh
    have part := card_sdiff_add_card_inter B A
    rw [rank _ hb,inter_comm B A] at part
    change distance A B + _ = k at part
    have hp := price (A ∩ B).card (by omega) (by omega)
    omega
  obtain ⟨C,hC,hdis,hlinked,hsep⟩ := exists_clusters M L (show (M : Set (Finset α)).Sized k from fun _ h => rank _ h)
  have incl {S} (hS : S ∈ C) : S ⊆ M := fun E h => hC ▸ mem_biUnion.mpr ⟨S,hS,h⟩
  have far {S T} (hs : S ∈ C) (ht : T ∈ C) (hne : S ≠ T) {A B} (ha : A ∈ S) (hb : B ∈ T) :
      (A ∩ B).card ≤ L := (gap A (incl hs ha) B (incl ht hb)).resolve_right
        (Nat.not_le_of_lt (hsep T ht S hs hne.symm B hb A ha))
  have hne (S) (hs : S ∈ C) := (hlinked S hs).nonempty
  have hearts (S) (hs : S ∈ C) : (heart V S).Nonempty := by
    by_contra! he
    obtain ⟨A,ha⟩ := hne S hs
    have near := linked_diameter (hlinked S hs) (by omega : 3*L<k) (fun E h => rank E (incl hs h))
      (fun E h B hb => gap E (incl hs h) B (incl hs hb))
    have hbad := empty A (incl hs ha) (by
      intro u hu
      have hm : ¬ ∀ E ∈ S, u ∈ E := fun hall => by
        have hmem : u ∈ heart V S := mem_filter.mpr ⟨supp _ (incl hs ha) hu,hall⟩
        simp [he] at hmem
      push Not at hm
      obtain ⟨E,hE,huE⟩ := hm
      exact ⟨E,incl hs hE,huE,near A ha E hE⟩)
    omega
  have low := cluster_count_of_hearts V C (hC.symm ▸ ht) hearts
  have high : C.card ≤ 3 := by
    by_contra! h
    obtain ⟨D,hD,hDc⟩ := exists_subset_card_eq (s := C) (n := 4) (by omega)
    obtain ⟨S,T,R,J,he,hS,hT,hR,_⟩ := sorted_clusters_four D hDc
    have hs : S ∈ C := hD (by simp [he])
    have ht' : T ∈ C := hD (by simp [he])
    have hr : R ∈ C := hD (by simp [he])
    have hj : J ∈ C := hD (by simp [he])
    simp only [mem_insert,mem_singleton,not_or] at hS hT
    obtain ⟨A,ha⟩ := hne S hs
    obtain ⟨B,hb⟩ := hne T ht'
    obtain ⟨K,hK⟩ := hne R hr
    obtain ⟨E,hE⟩ := hne J hj
    let W := A \ ((B ∪ K) ∪ E)
    have hbound := lost_union A (B ∪ K) E
    rw [inter_union_distrib_left] at hbound
    have h₂ := card_union_le (A ∩ B) (A ∩ K)
    have a₁ := far hs ht' hS.1 ha hb
    have a₂ := far hs hr hS.2.1 ha hK
    have a₃ := far hs hj hS.2.2 ha hE
    have ac := rank A (incl hs ha)
    obtain ⟨U,hu,huc⟩ := exists_subset_card_eq (s := W) (n := q) (by dsimp [W]; omega)
    have hh := missing_rows_loss V M hk (by omega : q ≤ k) hn rank supp ht A B K U (incl hs ha) (incl ht' hb) (incl hr hK)
      (far ht' hr hT.1 hb hK) (fun u h => by have := hu h; dsimp [W] at this; grind) huc (by
        intro u h
        have hnE := (mem_sdiff.mp (hu h)).2
        exact ⟨E,incl hj hE,fun hh => hnE (mem_union_right _ hh),far ht' hj hT.2 hb hE,far hr hj hR hK hE⟩)
    omega
  have hc : C.card=3 := by omega
  have large (S) (hs : S ∈ C) : k-(2*L+q-1) ≤ (heart V S).card := by
    by_contra! sm
    obtain ⟨A,ha⟩ := hne S hs
    obtain ⟨T,R,hTR,eq⟩ := card_eq_two.mp (show (C.erase S).card=2 by rw [card_erase_of_mem hs,hc])
    have hT : T ∈ C.erase S := by simp [eq]
    have hR : R ∈ C.erase S := by simp [eq]
    obtain ⟨hTS,ht'⟩ := mem_erase.mp hT
    obtain ⟨hRS,hr⟩ := mem_erase.mp hR
    obtain ⟨B,hb⟩ := hne T ht'
    obtain ⟨K,hK⟩ := hne R hr
    let W := A \ heart V S
    have hW : W.card=k-(heart V S).card := by rw [show W.card=_ from card_sdiff_of_subset (heart_subset ha),rank _ (incl hs ha)]
    have hWB : (W ∩ B).card ≤ L := (card_le_card (inter_subset_inter_right sdiff_subset)).trans (far hs ht' hTS.symm ha hb)
    have hWK : (W ∩ K).card ≤ L := (card_le_card (inter_subset_inter_right sdiff_subset)).trans (far hs hr hRS.symm ha hK)
    have hh := lost_union W B K
    obtain ⟨U,hu,hu8⟩ := exists_subset_card_eq (s := W \ (B ∪ K)) (n := q) (by omega)
    have bad := missing_rows_loss V M hk (by omega : q ≤ k) hn rank supp ht A B K U (incl hs ha) (incl ht' hb) (incl hr hK)
      (far ht' hr hTR hb hK) (fun u h => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp (hu h)).1).1,(mem_sdiff.mp (hu h)).2⟩) hu8 (by
        intro u h
        obtain ⟨hA,hout⟩ := mem_sdiff.mp (mem_sdiff.mp (hu h)).1
        have nall : ¬ ∀ E ∈ S, u ∈ E := fun hall => hout (mem_filter.mpr ⟨supp _ (incl hs ha) hA,hall⟩)
        push Not at nall
        obtain ⟨E,he,hue⟩ := nall
        exact ⟨E,incl hs he,hue,far ht' hs hTS hb he,far hr hs hRS hK he⟩)
    omega
  refine ⟨⟨C,hc,hC,hne,large,?_,hdis,fun _ hs _ ht ne _ ha _ hb => far hs ht ne ha hb⟩⟩
  intro S hs T ht' hne'
  obtain ⟨R,hR⟩ := sdiff_nonempty_of_card_lt_card (show ({S,T} : Finset _).card < C.card by rw [card_pair hne',hc]; decide)
  obtain ⟨hr,hnr⟩ := mem_sdiff.mp hR
  simp only [mem_insert,mem_singleton,not_or] at hnr
  have he : C={S,T,R} := (eq_of_subset_of_card_le (insert_subset hs (insert_subset ht' (singleton_subset_iff.mpr hr)))
    (by rw [hc,card_triple_eq_three_iff.mpr ⟨hne',Ne.symm hnr.1,Ne.symm hnr.2⟩])).symm
  have eq : S ∪ T ∪ R=M := by simpa [he,union_assoc] using hC
  exact disjoint_hearts S T R (eq.symm ▸ ht) (hearts R hr)

/-- Lemma 5.1 with the original three numerical hypotheses. The variable
parameters also give the structural reduction used in the computational range. -/
theorem structural_partition (V : Finset α) (M : Family α) {k L q B : ℕ}
    (hk : 2 ≤ k) (hq : 0 < q) (cut : 3*L+q ≤ k) (hn : 3*k ≤ V.card)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3)
    (room : boxCount V.card (k-1) [k,k,k] < (coversOf V (k-1) M).card+B)
    (p₁ : B ≤ boxCount (V.card-k) (k-1) [k-L-1,L+1,k])
    (p₂ : B ≤ ∑ i ∈ range (k-L), boxCount (V.card-k-L) (k-2) [i+1,k])
    (qprice : B ≤ ∑ i ∈ range q, boxCount (V.card-k-(i+1)) (k-2) [k-2*L,k-2*L]) :
    Nonempty (CorePartition V M k L q) := by
  apply partition_with_budget V M hk hq cut hn rank supp ht room _ _ qprice
  · intro a ha hb
    let v := V.card-k
    have swap (i j : ℕ) : boxCount v (k-1) [i,j,k]=boxCount v (k-1) [j,i,k] :=
      box_perm (List.Perm.swap j i [k]) _ _
    have price (i j : ℕ) (sm : L+1 ≤ i) (ord : i ≤ j) (sum : i+j=k) :
        B ≤ boxCount v (k-1) [i,j,k] := by
      have h := box_balance sm ord v (k-1) [k]
      rw [sum,show k-(L+1)=k-L-1 by omega,swap] at h
      exact p₁.trans h
    rcases le_total (k-a) a with h|h
    · exact price _ _ (by omega) h (by omega)
    · rw [swap]; exact price _ _ ha h (by omega)
  · intro A hA miss
    have h := empty_rows_loss V M (L := L) (q := k-L) hk (by omega) hn rank ht A hA (supp A hA) miss
    have eq : (∑ j ∈ range (k-L), boxCount (V.card-k-L) (k-2) [k-(L+(k-L)-(j+1)),k]) =
        ∑ j ∈ range (k-L), boxCount (V.card-k-L) (k-2) [j+1,k] := by
      apply sum_congr rfl
      intro j hj
      rw [show k-(L+(k-L)-(j+1))=j+1 by have := mem_range.mp hj; omega]
    rw [eq] at h; omega

/-- Lemma 5.1 specialized to the budget used in the main theorem. -/
theorem long_three_parts (V : Finset α) (M : Family α) {k : ℕ} (hk : 1000 ≤ k) (hn : 12*k-1 ≤ V.card)
    (rank : ∀ E ∈ M, E.card=k) (supp : ∀ E ∈ M, E ⊆ V) (ht : CoverAtLeast M 3)
    (budget : boxCount V.card (k-1) [k,k,k] < (coversOf V (k-1) M).card+3*pointLoss (V.card-k) k) :
    Nonempty (ThreeParts V M k) := by
  have P (a : ℕ) (lo : 4+1 ≤ a) (hi : a+4+1 ≤ k) :
      3*pointLoss (V.card-k) k ≤ boxCount (V.card-k) (k-1) [k-a,a,k] :=
    medium_intersection_price hk (by omega) lo (by omega)
  have E (A : Finset α) (hA : A ∈ M) (miss : ∀ u ∈ A, ∃ E ∈ M, u ∉ E ∧ (E \ A).card ≤ 4) :=
    empty_heart_loss V M hk hn rank ht A hA (supp A hA) miss
  obtain ⟨p⟩ := partition_with_budget V M (L := 4) (q := 8) (by omega) (by decide)
    (by omega) (by omega) rank supp ht budget P E (eight_rows_price hk (by omega))
  exact ⟨⟨p.groups,p.count,p.union_eq,p.nonempty,p.large,p.disjoint⟩⟩

end Tau4Covering
