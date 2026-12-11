module

public import Tau4Covering.TripleLoss

/-! # The equality example in Lemma Б.7 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Three edges with petals uv, uw and xy attain the loss bound for an
off-list triple. Both sides are multiplied by the avoidance layer size. -/
theorem off_list_loss_attained (V K : Finset α) (p : Fin 5 ↪ α) (k r : ℕ)
    (hk : 2≤k) (hr : 3≤r) (size : K.card=k-2) (sub : K ⊆ V)
    (inside : ∀ i, p i ∈ V) (fresh : ∀ i, p i ∉ K) :
    let A := insert (p 0) (insert (p 1) K)
    let B := insert (p 0) (insert (p 2) K)
    let C := insert (p 3) (insert (p 4) K)
    (misses V r {A,B,C}).card + 2*(V.card-k-1).choose r =
      3*(V.card-k).choose r + (V.card-k-3).choose (r-2) := by
  let A := insert (p 0) (insert (p 1) K)
  let B := insert (p 0) (insert (p 2) K)
  let C := insert (p 3) (insert (p 4) K)
  let E (X : Finset α) := (V \ X).powersetCard r
  let b := V.card-k
  have count (X : Finset α) (h : X ⊆ V) : (E X).card=(V.card-X.card).choose r := by
    simp [E,card_sdiff_of_subset h]
  have ha : A ⊆ V := insert_subset (inside 0) (insert_subset (inside 1) sub)
  have hb : B ⊆ V := insert_subset (inside 0) (insert_subset (inside 2) sub)
  have hc : C ⊆ V := insert_subset (inside 3) (insert_subset (inside 4) sub)
  have nA : A.card=k := by simp [A,fresh,p.injective.eq_iff,size]; omega
  have nB : B.card=k := by simp [B,fresh,p.injective.eq_iff,size]; omega
  have nC : C.card=k := by simp [C,fresh,p.injective.eq_iff,size]; omega
  have nab : (A ∪ B).card=k+1 := by
    have e : A ∪ B=insert (p 0) (insert (p 1) (insert (p 2) K)) := by ext; simp [A,B]; tauto
    rw [e]; simp [fresh,p.injective.eq_iff,size]; omega
  have nac : (A ∪ C).card=k+2 := by
    have e : A ∪ C=insert (p 0) (insert (p 1) (insert (p 3) (insert (p 4) K))) := by ext; simp [A,C]; tauto
    rw [e]; simp [fresh,p.injective.eq_iff,size]; omega
  have nbc : (B ∪ C).card=k+2 := by
    have e : B ∪ C=insert (p 0) (insert (p 2) (insert (p 3) (insert (p 4) K))) := by ext; simp [B,C]; tauto
    rw [e]; simp [fresh,p.injective.eq_iff,size]; omega
  have nabc : (A ∪ B ∪ C).card=k+3 := by
    have e : A ∪ B ∪ C=insert (p 0) (insert (p 1) (insert (p 2) (insert (p 3) (insert (p 4) K)))) := by
      ext; simp [A,B,C]; tauto
    rw [e]; simp [fresh,p.injective.eq_iff,size]; omega
  have h := card_triple_union (E A) (E B) (E C)
  have both (X Y : Finset α) : E X ∩ E Y=E (X ∪ Y) := avoiding_inter V X Y r
  simp only [both] at h
  rw [count _ ha,count _ hb,count _ hc,count _ (union_subset ha hb),
    count _ (union_subset ha hc),count _ (union_subset hb hc),count _ (union_subset (union_subset ha hb) hc),
    nA,nB,nC,nab,nac,nbc,nabc] at h
  have e : misses V r {A,B,C}=E A ∪ E B ∪ E C := by simp [misses_eq_biUnion,E,union_assoc]
  have p₁ := avoidCount_step b r 1 (by omega)
  have p₂ := avoidCount_step b r 2 (by omega)
  have p₃ := avoidCount_step b (r-1) 2 (by omega)
  change (misses V r {A,B,C}).card + 2*(b-1).choose r=3*b.choose r+(b-3).choose (r-2)
  rw [e]
  simp only [← Nat.sub_sub] at h
  simp only [Nat.reduceAdd,show r-1-1=r-2 by omega] at p₁ p₂ p₃
  dsimp [b] at *
  omega

end Tau4Covering
