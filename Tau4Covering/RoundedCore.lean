module

public import Tau4Covering.HalfRecursion
import Mathlib.Tactic.Ring

/-! # Removing the divisibility assumption in the two-size theorem -/

@[expose] public section
namespace Tau4Covering
open Finset
open scoped Classical

private theorem next_rank {t k : ℕ} (ht : 3≤t) (hk : (2^t).choose 2+2≤k) :
    ∃ K : ℕ, k≤K ∧ 2^(t-1) ∣ K ∧ (2^t-1)*(K/2^(t-1))≤2*k ∧ 3*K<4*k ∧ K+4≤2*k := by
  let L : ℕ := 2^(t-1)
  have l : 4≤L := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤t-1)
  have m : (2:ℕ)^t=2*L := by dsimp [L]; rw [Nat.mul_comm,← pow_succ,show t-1+1=t by omega]
  have e : (2^t).choose 2=(2*L-1)*L := by
    have h := Nat.choose_succ_right_eq (2^t) 1
    rw [m,Nat.choose_one_right] at h
    change (2*L).choose 2*2=2*L*(2*L-1) at h
    rw [m]
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0<2)
    rw [h]; ring
  rw [e] at hk
  let q := k/L+1
  have large : 2*L≤q := by
    have b : 2*L-1≤k/L := (Nat.le_div_iff_mul_le (by omega : 0<L)).mpr (by omega)
    dsimp [q]; omega
  have cap := Nat.div_add_mod k L
  have lt := Nat.mod_lt k (by omega : 0<L)
  have room : k≤L*q ∧ L*q≤k+L := by dsimp [q]; rw [Nat.mul_add,Nat.mul_one]; omega
  have big := Nat.mul_le_mul_right L (show 7≤2*L-1 by omega)
  refine ⟨L*q,room.1,⟨q,rfl⟩,?_,by omega,by omega⟩
  change (2^t-1)*(L*q/L) ≤ _
  rw [m,Nat.mul_div_cancel_left _ (by omega : 0<L),Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
  omega

/-- Inject the actual support of the binary construction into the available
points. Trimming each row preserves the covering threshold. -/
theorem rounded_projective_core {n k t : ℕ} (ht : 3≤t) (hk : 2^t+2≤k)
    (gap : (2^t).choose 2+2≤k) (x : Fin n) (hn : n=2*k+1) :
    ∃ G : Family (Fin n), G.card=2^t-1 ∧ (∀ A ∈ G, A ⊆ univ.erase x) ∧
      (G : Set (Finset (Fin n))).Sized k ∧ (G : Set (Finset (Fin n))).Intersecting ∧
      CoverAtLeast G t ∧ ∀ A ∈ G, ∀ B ∈ G, A ≠ B → 2≤distance A B := by
  obtain ⟨K,kk,d,room,over,far⟩ := next_rank ht gap
  let W := (univ : Finset (Fin (2*K)))
  obtain ⟨G,szG,_,sz,_,cov,supp,_,dist⟩ :=
    projective_core W ht (by omega : 2^t≤K) d (by simp [W])
  let S := G.biUnion id
  let V := (univ : Finset (Fin n)).erase x
  have hv : V.card=2*k := by simp [V,card_erase_of_mem,hn]
  have r : Fintype.card ↥S ≤ Fintype.card ↥V := by
    rw [Fintype.card_coe,Fintype.card_coe,hv,show S.card=_ from supp]; exact room
  obtain ⟨e⟩ : Nonempty (↥S ↪ ↥V) := Function.Embedding.nonempty_iff_card_le.mpr r
  let f : Fin (2*K) → Fin n := fun i => if h : i ∈ S then (e ⟨i,h⟩).val else x
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    change i ∈ S at hi
    change j ∈ S at hj
    simp only [f,dite_eq_left hi,dite_eq_left hj] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  have sub (A) (h : A ∈ G) : A ⊆ S := fun _ h' => mem_biUnion.mpr ⟨A,h,h'⟩
  have ex (A : Finset (Fin (2*K))) : ∃ B, A ∈ G → B ⊆ A ∧ B.card=k := by
    by_cases h : A ∈ G
    · obtain ⟨B,hB,c⟩ := exists_subset_card_eq (s:=A) (n:=k) (by rw [sz h]; omega)
      exact ⟨B,fun _ => ⟨hB,c⟩⟩
    · exact ⟨∅,fun z => (h z).elim⟩
  choose B hB using ex
  have inS A (h : A ∈ G) := (hB A h).1.trans (sub A h)
  let E := fun A => (B A).image f
  have rank A (h : A ∈ G) : (E A).card=k := (card_image_of_injOn (inj.mono (inS A h))).trans (hB A h).2
  have pair A (ha : A ∈ G) C (hc : C ∈ G) (ne : A≠C) : 2≤distance (E A) (E C) ∧ (E A ∩ E C).Nonempty := by
    have de := dist A ha C hc ne
    change 2*(C \ A).card=K at de
    have lo := card_sdiff_add_card_inter C A
    rw [sz hc,inter_comm] at lo
    have di := card_sdiff_add_card_inter (E C) (E A)
    rw [rank _ hc,inter_comm] at di
    have cu := card_union_add_card_inter (E A) (E C)
    rw [rank _ ha,rank _ hc] at cu
    have lim : (E A ∩ E C).card ≤ (A ∩ C).card := by
      have sub' : E A ∩ E C ⊆ (A ∩ C).image f := by
        intro z hz
        obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_inter.mp hz).1
        obtain ⟨j,hj,ej⟩ := mem_image.mp (mem_inter.mp hz).2
        have ij : i=j := inj (inS A ha hi) (inS C hc hj) (eq.trans ej.symm)
        subst j
        exact mem_image.mpr ⟨i,mem_inter.mpr ⟨(hB A ha).1 hi,(hB C hc).1 hj⟩,eq⟩
      exact (card_le_card sub').trans card_image_le
    have union : (E A ∪ E C).card ≤ (A ∪ C).card := by
      have sub' : E A ∪ E C ⊆ (A ∪ C).image f := by
        unfold E
        rw [← image_union]
        exact image_mono f (union_subset_union (hB A ha).1 (hB C hc).1)
      exact (card_le_card sub').trans card_image_le
    have old := card_union_add_card_inter A C
    rw [sz ha,sz hc] at old
    unfold distance
    exact ⟨by omega,card_pos.mp (by omega)⟩
  have sep : Set.InjOn E G := by
    intro A ha C hc eq
    by_contra ne
    have h := (pair A ha C hc ne).1
    simp [eq,distance] at h
  refine ⟨G.image E,(card_image_of_injOn sep).trans szG,?_,?_,?_,?_,?_⟩
  · intro P hp z hz
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    change f i ∈ V
    simp only [f,dite_eq_left (inS A ha hi)]
    exact (e ⟨i,inS A ha hi⟩).property
  · intro P hp
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    exact rank A ha
  · intro P hp Q hq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hq
    apply not_disjoint_iff_nonempty_inter.mpr
    by_cases ne : A=C
    · rw [ne,inter_self]; exact card_pos.mp (by rw [rank _ hc]; omega)
    · exact (pair A ha C hc ne).2
  · intro D hD
    let P := S.filter (fun i => f i ∈ D)
    have inc : P.image f ⊆ D := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2
    have le := card_le_card inc
    have pi : Set.InjOn f P := by
      intro i hi j hj eq
      exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 eq
    rw [card_image_of_injOn pi] at le
    apply le_trans _ le
    apply cov
    intro A ha
    obtain ⟨z,hz,h⟩ := hD _ (mem_image_of_mem E ha)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨i,mem_filter.mpr ⟨inS A ha hi,hz⟩,(hB A ha).1 hi⟩
  · intro P hp Q hq ne
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hq
    exact (pair A ha C hc (fun eq => ne (eq ▸ rfl))).1

theorem rounded_projective_family {n k t : ℕ} (ht : 3≤t) (hk : 2^t+2≤k)
    (gap : (2^t).choose 2+2≤k) (hn : n=2*k+1) :
    ∃ F : Family (Fin n), HalfAdmissible n k (t+1) F ∧ F.card+(2^t-1)*(k-1)=(2*k).choose (k-1) := by
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  have v : V.card=2*k := by simp [V,card_erase_of_mem,hn]
  obtain ⟨G,szG,sub,sz,hi,cov,dist⟩ := rounded_projective_core ht hk gap x hn
  have tk : t<k := (Nat.lt_two_pow_self (n := t)).trans_le (by omega)
  let r := k-1
  let F := star univ x r G
  have unif : (G : Set (Finset (Fin n))).Sized (r+1) := by rwa [show r+1=k by dsimp [r]; omega]
  have noMeet : (G : Set (Finset (Fin n))).PairwiseDisjoint (fun A => (V \ A).powersetCard r) := by
    intro A ha B hb ne
    change Disjoint ((V \ A).powersetCard r) ((V \ B).powersetCard r)
    rw [Finset.disjoint_iff_inter_eq_empty,← card_eq_zero,avoiding_pair_card _ (sub A ha) (sub B hb),v,sz ha]
    have d := dist _ ha _ hb ne
    change 2≤(B \ A).card at d
    exact Nat.choose_eq_zero_of_lt (by dsimp [r]; omega)
  have miss : (misses V r G).card=G.card*k := by
    rw [misses_eq_biUnion,card_biUnion noMeet]
    apply sum_const_nat
    intro A h
    rw [card_powersetCard,card_sdiff_of_subset (sub A h),v,sz h,show 2*k-k=k by omega]
    dsimp [r]
    rw [Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
  have all := covers_add_misses V r G
  rw [v,miss] at all
  have card := card_star univ x r G (fun A h => (subset_erase.mp (sub A h)).2)
  change F.card=G.card+(coversOf V r G).card at card
  have comp : (2^t-1)*(k-1)+(2^t-1)=(2^t-1)*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  refine ⟨F,⟨?_,intersecting_star hi,?_⟩,?_⟩
  · have h := sized_star (x := x) (V := univ) unif
    change (F : Set (Finset (Fin n))).Sized (r+1) at h
    rwa [show r+1=k by dsimp [r]; omega] at h
  · apply coverAtLeast_star sub (fun A h => (sz h) ▸ tk) (by dsimp [r]; omega) _ cov
    simp only [card_univ,Fintype.card_fin]; dsimp [r]; omega
  · rw [szG] at card all; change _=(2*k).choose r; omega

/-- The projective comparison now applies to every rank above the
quadratic threshold in the number of core edges. -/
theorem higher_half_all {n k t : ℕ} (ht : 3≤t) (hk : 2^t+2≤k)
    (gap : (2^t).choose 2+2≤k) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k (t+1) F)
    (best : ∀ G, HalfAdmissible n k (t+1) G → G.card≤F.card)
    (x : Fin n) (min : ∀ y, (away F x).card≤(away F y).card) :
    2^t-2 ≤ (away F x).card ∧ (away F x).card ≤ 2^t-1 := by
  obtain ⟨G,ad,e⟩ := rounded_projective_family ht hk gap hn
  have := best G ad
  exact higher_half_near ht hk gap hn F hf (by omega) x min

theorem tau_five_all {n k : ℕ} (hk : 122≤k) (hn : n=2*k+1) :
    (∃ G : Family (Fin n), HalfAdmissible n k 5 G ∧ G.card+15*(k-1)=(2*k).choose (k-1)) ∧
    ∀ F : Family (Fin n), HalfAdmissible n k 5 F →
      (∀ G, HalfAdmissible n k 5 G → G.card≤F.card) →
      ∀ x : Fin n, (∀ y, (away F x).card≤(away F y).card) →
        14 ≤ (away F x).card ∧ (away F x).card ≤ 15 :=
  ⟨rounded_projective_family (t:=4) (by decide) (by omega) hk hn,
    fun F hf best x h => higher_half_all (t:=4) (by decide) (by omega) hk hn F hf best x h⟩

end Tau4Covering
