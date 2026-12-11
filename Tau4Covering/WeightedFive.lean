module

public import Tau4Covering.ColumnTypes
public import Tau4Covering.ThreeEdgeDeficit
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Sigma

/-! # Realization of the weighted feasibility conditions in Appendix Д.5 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- A feasible table of absent types yields an intersecting family with
covering number at least five and deficit at most m(k−1). Distinctness of
the labels of the core edges is unnecessary for this upper bound. -/
theorem weighted_five_construction {n k m : ℕ} (hk : 5≤k) (ground : n=2*k+1) (hm : 1≤m)
    (few : m≤k-1) (C : Family (Fin m)) (w : Finset (Fin m) → ℕ)
    (positive : ∀ S ∈ C,0<w S) (size : (∑ S ∈ C,w S)≤2*k)
    (rank : ∀ i : Fin m,(∑ S ∈ C, if i ∉ S then w S else 0)=k)
    (triple : ∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C,(A ∩ B ∩ D).Nonempty) (noPair : CoverAtLeast C 3) :
    ∃ (x : Fin n) (G F : Family (Fin n)), G.card≤m ∧ CoverAtLeast G 4 ∧ F=star univ x (k-1) G ∧
      (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 5 ∧
      (2*k).choose (k-1) ≤ F.card+m*(k-1) := by
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  have v : V.card=2*k := by simp [V,card_erase_of_mem,ground]
  let W := (S : ↥C) × Fin (w S.val)
  have room : Fintype.card W ≤ Fintype.card ↥V := by
    change Fintype.card ((S : ↥C) × Fin (w S.val))≤_
    simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,v,Finset.univ_eq_attach]
    rw [Finset.sum_attach]; exact size
  obtain ⟨embed⟩ : Nonempty (W ↪ ↥V) := Function.Embedding.nonempty_iff_card_le.mpr room
  let f := embed.trans (Function.Embedding.subtype (· ∈ V))
  let I (i : Fin m) := (univ : Finset ↥C).filter (fun S => i ∉ S.val)
  let E (i : Fin m) := ((I i).sigma fun S => (univ : Finset (Fin (w S.val)))).map f
  let G := univ.image E
  have em (i : Fin m) (q : W) : f q ∈ E i ↔ i ∉ q.1.val := by
    change f q ∈ ((I i).sigma (fun S : ↥C => (univ : Finset (Fin (w S.val))))).map f ↔ _
    rw [Finset.mem_map',Finset.mem_sigma]; simp [I]
  have present (i : Fin m) : E i ∈ G := mem_image_of_mem E (mem_univ i)
  have sub (A) (h : A ∈ G) : A ⊆ V := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    intro q hq; obtain ⟨s,_,rfl⟩ := mem_map.mp hq
    exact (embed s).property
  have sz (i : Fin m) : (E i).card=k := by
    change (((I i).sigma (fun S : ↥C => (univ : Finset (Fin (w S.val))))).map f).card=k
    rw [card_map,Finset.card_sigma]; simp only [card_univ,Fintype.card_fin,I,sum_filter,Finset.univ_eq_attach]
    simpa only [← sum_attach C] using rank i
  have uniform : (G : Set (Finset (Fin n))).Sized k := by
    intro A h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact sz i
  have rep (S) (hs : S ∈ C) : ∃ q : Fin n, ∀ i : Fin m,q ∈ E i ↔ i ∉ S := by
    let a : W := ⟨⟨S,hs⟩,⟨0,positive _ hs⟩⟩
    exact ⟨f a,fun i => em i a⟩
  have inter : (G : Set (Finset (Fin n))).Intersecting := by
    intro A ha B hb; obtain ⟨i,_,rfl⟩ := mem_image.mp ha; obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    obtain ⟨S,hs,ni,nj⟩ : ∃ S ∈ C,i ∉ S ∧ j ∉ S := by
      by_contra! h
      have cover : Covers C {i,j} := by
        intro S hs; by_cases m : i ∈ S
        · exact ⟨i,by simp,m⟩
        · exact ⟨j,by simp,h S hs m⟩
      have m := noPair _ cover; have u := card_le_two (a := i) (b := j); omega
    obtain ⟨q,hq⟩ := rep _ hs
    exact not_disjoint_iff.mpr ⟨q,(hq i).2 ni,(hq j).2 nj⟩
  have someType : C.Nonempty := by
    by_contra! empty
    have z := rank ⟨0,by omega⟩; simp [empty] at z; omega
  have proxy (q : Fin n) : ∃ S ∈ C,∀ i ∈ S, q ∉ E i := by
    by_cases hit : ∃ p : W,f p=q
    · obtain ⟨p,rfl⟩ := hit
      exact ⟨p.1.val,p.1.property,fun i hi h => (em i p).1 h hi⟩
    · obtain ⟨S,hs⟩ := someType
      refine ⟨S,hs,?_⟩; intro i _ h; obtain ⟨p,_,rfl⟩ := mem_map.mp h; exact hit ⟨p,rfl⟩
  have lower : CoverAtLeast G 4 := by
    intro D cover; by_contra! small
    obtain ⟨Q,dq,_,qs⟩ := exists_subsuperset_card_eq (subset_univ D) (by omega : D.card≤3)
      (by simp; omega : 3≤(univ : Finset (Fin n)).card)
    obtain ⟨a,b,c,_,_,_,qeq⟩ := card_eq_three.mp qs
    obtain ⟨A,hA,skipA⟩ := proxy a; obtain ⟨B,hB,skipB⟩ := proxy b; obtain ⟨S,hS,skipS⟩ := proxy c
    obtain ⟨i,mem⟩ := triple _ hA _ hB _ hS
    obtain ⟨⟨a',b'⟩,c'⟩ := (show (i ∈ A ∧ i ∈ B) ∧ i ∈ S by simpa only [mem_inter] using mem)
    obtain ⟨z,hz,hit⟩ := cover _ (present i)
    have inQ := dq hz; rw [qeq] at inQ
    rcases (show z=a ∨ z=b ∨ z=c by simpa using inQ) with rfl|rfl|rfl
    · exact skipA i a' hit
    · exact skipB i b' hit
    · exact skipS i c' hit
  have cap : G.card≤m := card_image_le.trans_eq (by simp)
  have familySize := sized_star (x := x) (V := univ) (r := k-1) (G := G) (by rwa [show k-1+1=k by omega])
  rw [show k-1+1=k by omega] at familySize
  have five := coverAtLeast_star sub (fun A h => (uniform h) ▸ (by omega : 4<k)) (cap.trans few) (by simp; omega) lower
  refine ⟨x,G,star univ x (k-1) G,cap,lower,rfl,familySize,intersecting_star inter,five,?_⟩
  have loss : (misses V (k-1) G).card≤G.card*k := by
    rw [misses_eq_biUnion]
    apply (card_biUnion_le ..).trans_eq
    rw [sum_const_nat (fun A h => by
      rw [card_powersetCard,card_sdiff_of_subset (sub A h),v,uniform h,show 2*k-k=k by omega,
        Nat.choose_symm (show 1≤k by omega),Nat.choose_one_right])]
  have total := covers_add_misses V (k-1) G; rw [v] at total
  have price := Nat.mul_le_mul_right (k-1) cap
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one] at price
  rw [card_star _ _ _ _ (fun A h => (subset_erase.mp (sub A h)).2)]
  change (2*k).choose (k-1)≤G.card+(coversOf V (k-1) G).card+m*(k-1)
  have z := Nat.mul_sub m k 1; simp only [Nat.mul_one] at z
  have gm := Nat.mul_le_mul_left G.card (show 1≤k by omega)
  simp only [Nat.mul_one] at gm; omega

end Tau4Covering
