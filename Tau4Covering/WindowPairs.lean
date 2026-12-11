module

public import Tau4Covering.SixDistance
import Mathlib.Tactic.Ring

/-! # Close pairs and the Bonferroni bound in the lower window -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Number of ordered pairs of distinct edges at distance at most δ. -/
def closePairs (F : Family α) (δ : ℕ) :=
  ∑ B ∈ F, ((F.erase B).filter (fun A => distance A B ≤ δ)).card

private theorem sum_edge_distance (F : Family α) (B : Finset α) :
    (∑ A ∈ F, distance A B) = ∑ x ∈ B, (away F x).card := by
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := B)
    (fun (A : Finset α) x => x ∉ A)
  have hc (A : Finset α) : B.bipartiteAbove (fun (D : Finset α) x => x ∉ D) A = B \ A := by
    ext x; simp [bipartiteAbove]
  simpa only [hc,distance,bipartiteBelow,away] using count

/-- Lemma В.1(c), in ordered-pair form. Each unordered pair contributes twice. -/
theorem close_pair_bound (F : Family α) {k δ : ℕ} (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F 3) (hd : δ+2 ≤ k) :
    3*F.card*k + closePairs F δ*(k-1-δ) ≤ F.card*(F.card-1)*(k-1) := by
  have row (B) (hb : B ∈ F) :
      3*k + ((F.erase B).filter (fun A => distance A B ≤ δ)).card*(k-1-δ) ≤ (F.card-1)*(k-1) := by
    let R := F.erase B
    let S := R.filter (fun A => distance A B ≤ δ)
    let T := R.filter (fun A => ¬distance A B ≤ δ)
    have low := sum_le_sum (s := B) (f := fun _ => 3) (g := fun x => (away F x).card)
      (fun x _ => three_away_of_intersecting hi ht x)
    rw [sum_const_nat (fun _ _ => rfl),size hb,← sum_edge_distance] at low
    have self : distance B B=0 := by simp [distance]
    have split := sum_filter_add_sum_filter_not R (fun A => distance A B ≤ δ) (fun A => distance A B)
    have small := sum_le_sum (s := S) (f := fun A => distance A B) (g := fun _ => δ)
      (fun A h => (mem_filter.mp h).2)
    have large := sum_le_sum (s := T) (f := fun A => distance A B) (g := fun _ => k-1) (by
      intro A h
      have ha := (mem_erase.mp (mem_filter.mp h).1).2
      have meet := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hi hb ha))
      have hc := card_sdiff_add_card_inter B A
      rw [size hb] at hc; change (B \ A).card ≤ k-1; omega)
    rw [sum_const_nat (fun _ _ => rfl)] at small large
    have e := sum_erase_add (F) (fun A => distance A B) hb
    rw [self,Nat.add_zero] at e
    have parts := card_filter_add_card_filter_not (s := R) (fun A => distance A B ≤ δ)
    change S.card+T.card=R.card at parts
    have head : R.card=F.card-1 := card_erase_of_mem hb
    change (∑ A ∈ S, _) + (∑ A ∈ T, _) = ∑ A ∈ R, _ at split
    change (∑ A ∈ R, _) = ∑ A ∈ F, _ at e
    have balance := congrArg (· *(k-1)) (parts.trans head)
    simp only [Nat.add_mul] at balance
    have refund := Nat.mul_add S.card δ (k-1-δ)
    rw [show δ+(k-1-δ)=k-1 by omega] at refund
    change 3*k + S.card*(k-1-δ) ≤ _
    omega
  have h := sum_le_sum row
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl),← sum_mul] at h
  change F.card*(3*k)+closePairs F δ*(k-1-δ) ≤ F.card*((F.card-1)*(k-1)) at h
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

/-- Bonferroni's inequality, counting overlaps twice to avoid division. -/
private theorem bonferroni (F : Finset α) {β : Type*} [DecidableEq β] (T : α → Finset β) :
    2*(∑ i ∈ F, (T i).card) ≤
      2*(F.biUnion T).card + ∑ j ∈ F, ∑ i ∈ F.erase j, (T i ∩ T j).card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    let U := F.biUnion T
    let z := ∑ i ∈ F, (T i ∩ T a).card
    have sumold (j) (hj : j ∈ F) : ∑ i ∈ (insert a F).erase j, (T i ∩ T j).card =
        (T a ∩ T j).card + ∑ i ∈ F.erase j, (T i ∩ T j).card := by
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,sum_insert (fun h => ha (mem_erase.mp h).2)]
    have overlap : U ∩ T a = F.biUnion (fun i => T i ∩ T a) := by ext x; simp [U]; grind
    have inter : (U ∩ T a).card ≤ z := overlap ▸ card_biUnion_le
    have exactCount := card_union_add_card_inter U (T a)
    rw [sum_insert ha,biUnion_insert,sum_insert ha,erase_insert ha]
    rw [sum_congr rfl sumold,sum_add_distrib]
    have sym : (∑ i ∈ F, (T a ∩ T i).card) = z := sum_congr rfl (fun i _ => by rw [inter_comm])
    rw [sym,union_comm]
    change 2*((T a).card+_) ≤ 2*(U ∪ T a).card+(z+(z+_))
    change 2*_ ≤ 2*U.card+_ at ih
    omega

/-- Lemma В.1(b). Here V.card = 2k+s, so only pairs of distance at most
s+1 can contribute any common avoided sets. -/
theorem window_miss_bound (V : Finset α) (F : Family α) {k s : ℕ}
    (hk : 2 ≤ k) (hv : V.card=2*k+s) (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k) :
    2*F.card*(k+s).choose (k-1) ≤ 2*(misses V (k-1) F).card + closePairs F (s+1)*(k+s-1).choose (k-1) := by
  let T (A : Finset α) := (V \ A).powersetCard (k-1)
  have cost (A) (ha : A ∈ F) : (T A).card = (k+s).choose (k-1) := by
    simp [T,card_sdiff_of_subset (sub A ha),hv,size ha,show 2*k+s-k=k+s by omega]
  have h := bonferroni F T
  rw [sum_const_nat cost,← misses_eq_biUnion] at h
  have price (B) (hb : B ∈ F) (A) (ha : A ∈ F.erase B) : (T A ∩ T B).card ≤
      if distance A B ≤ s+1 then (k+s-1).choose (k-1) else 0 := by
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    rw [show (T A ∩ T B).card=_ from avoiding_pair_card _ (sub A ha) (sub B hb),hv,size ha,
      show 2*k+s-k=k+s by omega]
    change (k+s-distance A B).choose (k-1) ≤ _
    split_ifs with near
    · have hp : 0 < distance A B := by
        by_contra! h
        have e : B ⊆ A := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero h))
        exact ne.symm (eq_of_subset_of_card_le e (by rw [size ha,size hb]))
      exact Nat.choose_le_choose _ (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega : k+s-distance A B < k-1)]
  have rows := sum_le_sum (s := F) (fun B hb => sum_le_sum (price B hb))
  simp_rw [← sum_filter,sum_const_nat (fun _ _ => rfl)] at rows
  rw [← sum_mul] at rows
  change _ ≤ closePairs F (s+1)*_ at rows
  rw [Nat.mul_assoc]
  omega

end Tau4Covering
