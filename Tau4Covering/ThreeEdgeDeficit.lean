module

public import Tau4Covering.FullDiversity
public import Tau4Covering.ClusterAccuracy
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The 3k−4 deficit for a small core on 2k points -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem half_single_loss {V A : Finset α} {k : ℕ} (pos : 1≤k) (ground : V.card=2*k)
    (rank : A.card=k) (support : A ⊆ V) : (misses V (k-1) {A}).card=k := by
  rw [misses_eq_biUnion,singleton_biUnion,card_powersetCard,card_sdiff_of_subset support,ground,rank,
    show 2*k-k=k by omega,Nat.choose_symm (show 1≤k by omega),Nat.choose_one_right]

private theorem half_pair_overlap {V A B : Finset α} {k : ℕ} (pos : 1≤k) (ground : V.card=2*k)
    (a : A ⊆ V) (b : B ⊆ V) (sa : A.card=k) (sb : B.card=k) (ne : A≠B) :
    ((V \ A).powersetCard (k-1) ∩ (V \ B).powersetCard (k-1)).card≤1 := by
  have far := distance_pos (sa.trans sb.symm) ne
  change 0<(B \ A).card at far
  rw [avoiding_pair_card _ a b,ground,sa]
  exact (Nat.choose_le_choose (k-1) (show 2*k-k-(B \ A).card≤k-1 by omega)).trans_eq (Nat.choose_self _)

theorem half_core_union_bound {V : Finset α} (M : Family α) {k : ℕ} (pos : 1≤k) (ground : V.card=2*k)
    (rank : ∀ A ∈ M, A.card=k) (support : ∀ A ∈ M,A ⊆ V) :
    M.card*k ≤ (misses V (k-1) M).card+M.card.choose 2 := by
  let C := M.image (fun A => ({A} : Family α))
  have eq : C.biUnion id=M := by ext; simp [C]
  have dis : (C : Set (Family α)).PairwiseDisjoint id := by
    intro S hS T hT ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hS; obtain ⟨B,hb,rfl⟩ := mem_image.mp hT
    have d : A≠B := fun e => ne (by rw [e])
    change Disjoint ({A} : Family α) {B}; simpa using d
  have h := cluster_loss_pairs (V := V) (r := k-1) C 1 dis (by
    intro S hS T hT ne A hA B hB
    obtain ⟨A',ha,rfl⟩ := mem_image.mp hS; obtain ⟨B',hb,rfl⟩ := mem_image.mp hT
    obtain rfl := mem_singleton.mp hA; obtain rfl := mem_singleton.mp hB
    exact half_pair_overlap pos ground (support _ ha) (support _ hb) (rank _ ha) (rank _ hb)
      (fun e => ne (by rw [e])))
  rw [eq,Nat.mul_one] at h
  change (∑ S ∈ M.image (fun A => ({A} : Family α)),(misses V (k-1) S).card)≤_ at h
  rw [sum_image (by intro A _ B _ e; simpa using e),sum_const_nat (fun A h => half_single_loss pos ground (rank A h) (support A h))] at h
  exact h

theorem half_three_loss {V : Finset α} (M : Family α) {k : ℕ} (hk : 3≤k) (ground : V.card=2*k)
    (size : M.card=3) (rank : ∀ A ∈ M,A.card=k) (support : ∀ A ∈ M,A ⊆ V) (cover : CoverAtLeast M 2) :
    3*k ≤ (misses V (k-1) M).card+1 := by
  obtain ⟨A,B,C,e,ab,ac,bc,order,order'⟩ := sort_triple size rank
  have ma : A ∈ M := by simp [e]
  have mb : B ∈ M := by simp [e]
  have mc : C ∈ M := by simp [e]
  have common : A ∩ B ∩ C=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨⟨xa,xb⟩,xc⟩ := (show (x ∈ A ∧ x ∈ B) ∧ x ∈ C by simpa only [mem_inter] using h)
    have ht := cover {x} (by simp [e,Covers,xa,xb,xc]); simp at ht
  have d₂ : 2≤distance A C := by
    by_contra! h
    have sz₁ := distance_symm ((rank A ma).trans (rank B mb).symm)
    have sz₂ := distance_symm ((rank A ma).trans (rank C mc).symm)
    have sub : A ⊆ (A \ B) ∪ (A \ C) := by
      intro x hx; by_contra no
      have m : x ∈ A ∩ B ∩ C := by simp [hx] at *; tauto
      simp [common] at m
    have m := (card_le_card sub).trans (card_union_le ..)
    change (B \ A).card=(A \ B).card at sz₁; change (C \ A).card=(A \ C).card at sz₂
    change (B \ A).card≤(C \ A).card at order; change (C \ A).card<2 at h
    rw [rank A ma] at m; omega
  let D (X : Finset α) := (V \ X).powersetCard (k-1)
  have miss : misses V (k-1) M=D A ∪ D B ∪ D C := by simp [e,D,misses_eq_biUnion,union_assoc]
  have price (X) (hX : X ∈ M) : (D X).card=k := by
    simp [D,card_sdiff_of_subset (support X hX),rank X hX,ground,
      show 2*k-k=k by omega,Nat.choose_symm (show 1≤k by omega)]
  have away (X Y : Finset α) (hX : X ∈ M) (hY : Y ∈ M) (dist : 2≤distance X Y) : (D X ∩ D Y).card=0 := by
    change 2≤(Y \ X).card at dist
    dsimp only [D]
    rw [avoiding_pair_card _ (support _ hX) (support _ hY),ground,rank _ hX]
    exact Nat.choose_eq_zero_of_lt (by omega)
  have sum := card_triple_union (D A) (D B) (D C)
  have first := half_pair_overlap (by omega) ground (support A ma) (support B mb) (rank A ma) (rank B mb) ab
  change (D A ∩ D B).card≤1 at first
  rw [away A C ma mc d₂,away B C mb mc (d₂.trans order'),price A ma,price B mb,price C mc,← miss] at sum
  omega

private theorem coarse_half_deficit {m k : ℕ} (hk : 7≤k) (many : 4≤m) (small : m≤k) :
    3*k+m+m.choose 2≤k*m+4 := by
  by_cases six : m≤6
  · interval_cases m <;> norm_num [Nat.choose] <;> omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7≤m)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le small
  have h := Nat.choose_succ_right_eq (7+a) 1
  simp only [Nat.choose_one_right,Nat.reduceAdd] at h
  rw [show 7+a-1=6+a by omega] at h
  ring_nf at h ⊢
  omega

/-- All cores of size at most k have the required deficit in the τ=3 comparison. -/
theorem half_small_three_gap {V : Finset α} (M : Family α) {k : ℕ} (hk : 7≤k) (ground : V.card=2*k)
    (rank : ∀ A ∈ M,A.card=k) (support : ∀ A ∈ M,A ⊆ V)
    (inter : (M : Set (Finset α)).Intersecting) (cover : CoverAtLeast M 2) (small : M.card≤k) :
    3*k+M.card ≤ (misses V (k-1) M).card+4 := by
  have base : 3≤M.card := by
    by_contra! little
    by_cases zero : M.card=0
    · have h := cover ∅ (by simp [card_eq_zero.mp zero,Covers]); simp at h
    by_cases one : M.card=1
    · obtain ⟨A,e⟩ := card_eq_one.mp one
      have A₀ := card_pos.mp (by rw [rank A (by simp [e])]; omega : 0<A.card)
      obtain ⟨x,hx⟩ := A₀; have h := cover {x} (by simp [e,Covers,hx]); simp at h
    obtain ⟨A,B,ne,e⟩ := card_eq_two.mp (by omega : M.card=2)
    obtain ⟨x,ha,hb⟩ := not_disjoint_iff.mp (inter (show A ∈ M by simp [e]) (show B ∈ M by simp [e]))
    have h := cover {x} (by simp [e,Covers,ha,hb]); simp at h
  by_cases three : M.card=3
  · have m := half_three_loss M (by omega) ground three rank support cover; omega
  · have m := half_core_union_bound M (by omega) ground rank support
    rw [Nat.mul_comm M.card k] at m
    have price := coarse_half_deficit hk (by omega) small; omega

end Tau4Covering
