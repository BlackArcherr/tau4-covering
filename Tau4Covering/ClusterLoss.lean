module

public import Tau4Covering.TripleLoss
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The loss across separated clusters (Appendix B.4) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Intersection losses for a pair of edges depend only on their distance. -/
theorem avoiding_pair_card {V A B : Finset α} (r : ℕ) (ha : A ⊆ V) (hb : B ⊆ V) :
    ((V \ A).powersetCard r ∩ (V \ B).powersetCard r).card =
      (V.card-A.card-(B \ A).card).choose r := by
  rw [avoiding_inter, card_powersetCard, card_sdiff_of_subset (union_subset ha hb),
    union_comm A B, ← card_sdiff_add_card B A]
  congr 1; omega

theorem avoidance_decay_scaled {b r A B : ℕ} (hr : 0 < r) (hBA : B ≤ A) (ratio : (A-B)*b ≤ A*r) (j : ℕ) :
    A^j * (b-j).choose r ≤ B^j * b.choose r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : A*(b-(j+1)).choose r ≤ B*(b-j).choose r := by
      by_cases hj : b-j ≤ r
      · have hz : (b-(j+1)).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hz]
      · let s := b-j
        have h := Nat.choose_mul_succ_eq (s-1) r
        rw [show s-1+1 = s by dsimp [s]; omega] at h
        rw [show b-(j+1) = s-1 by dsimp [s]; omega]
        change A*(s-1).choose r ≤ B*s.choose r
        apply Nat.le_of_mul_le_mul_right (c := s) _ (by dsimp [s]; omega)
        calc
          _ = A*((s-1).choose r*s) := by ac_rfl
          _ = s.choose r * (A*(s-r)) := by rw [h]; ac_rfl
          _ ≤ s.choose r * (B*s) := Nat.mul_le_mul_left _ (by
            have cheap := (Nat.mul_le_mul_left (A-B) (Nat.sub_le b j)).trans ratio
            change (A-B)*s ≤ A*r at cheap
            have eq := Nat.add_mul (A-B) B s
            rw [Nat.sub_add_cancel hBA] at eq
            rw [Nat.mul_sub]; omega)
          _ = _ := by ac_rfl
    rw [pow_succ, pow_succ]
    calc
      _ = A^j*(A*(b-(j+1)).choose r) := by ac_rfl
      _ ≤ A^j*(B*(b-j).choose r) := Nat.mul_le_mul_left _ step
      _ = B*(A^j*(b-j).choose r) := by ac_rfl
      _ ≤ B*(B^j*b.choose r) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

theorem avoidance_decay {b r : ℕ} (hr : 0 < r) (ratio : 9*b ≤ 100*r) (j : ℕ) :
    100^j * (b-j).choose r ≤ 91^j * b.choose r :=
  avoidance_decay_scaled hr (by decide : 91 ≤ 100) ratio j

/-- A separation of 251 points makes the overlap small uniformly in the whole
linear range. The weaker rational constant suffices even for ordered pairs. -/
theorem far_overlap {n k : ℕ} (hk : 1000 ≤ k) (hmax : n ≤ 12*k) :
    10^10*(n-1-k-251).choose (k-1) ≤ (n-1-k).choose (k-1) := by
  let b := n-1-k
  let r := k-1
  have ha := avoidance_decay (b := b) (r := r) (by dsimp [r]; omega)
    (by dsimp [r,b]; omega) 251
  have hnum : 10^10*(91:ℕ)^251 ≤ 100^251 := by decide
  apply Nat.le_of_mul_le_mul_left (c := 91^251) _ (by decide)
  calc
    _ = (10^10 * 91^251)*(b-251).choose r := by dsimp [b,r]; ac_rfl
    _ ≤ 100^251*(b-251).choose r := Nat.mul_le_mul_right _ hnum
    _ ≤ _ := ha

theorem misses_inter_le {V : Finset α} {r : ℕ} {S T : Family α} (q : ℕ)
    (bound : ∀ A ∈ S, ∀ B ∈ T,
      ((V \ A).powersetCard r ∩ (V \ B).powersetCard r).card ≤ q) :
    (misses V r S ∩ misses V r T).card ≤ S.card*T.card*q := by
  let E (A B : Finset α) := (V \ A).powersetCard r ∩ (V \ B).powersetCard r
  have hsub : misses V r S ∩ misses V r T ⊆ S.biUnion (fun A => T.biUnion (E A)) := by
    intro P hp
    obtain ⟨hs, ht⟩ := mem_inter.mp hp
    rw [misses_eq_biUnion] at hs ht
    obtain ⟨A, hA, ha⟩ := mem_biUnion.mp hs
    obtain ⟨B, hB, hb⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨A,hA,mem_biUnion.mpr ⟨B,hB,mem_inter.mpr ⟨ha,hb⟩⟩⟩
  have inner (A) (hA : A ∈ S) : (T.biUnion (E A)).card ≤ T.card*q :=
    card_biUnion_le.trans ((sum_le_sum (bound A hA)).trans_eq (sum_const_nat (fun _ _ => rfl)))
  rw [Nat.mul_assoc]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    ((sum_le_sum inner).trans_eq (sum_const_nat (fun _ _ => rfl))))

/-- Bonferroni bound for an arbitrary partition of the core. The quadratic
error counts ordered pairs of edges. -/
theorem cluster_loss_le {V : Finset α} {r : ℕ} (C : Finset (Family α)) (q : ℕ)
    (hd : (C : Set (Family α)).PairwiseDisjoint id)
    (hcross : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ A ∈ S, ∀ B ∈ T,
      ((V \ A).powersetCard r ∩ (V \ B).powersetCard r).card ≤ q) :
    ∑ S ∈ C, (misses V r S).card ≤ (misses V r (C.biUnion id)).card + (C.biUnion id).card^2*q := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert S C hn ih =>
    let M := C.biUnion id
    have old := ih (fun _ hA _ hB hn => hd (mem_insert_of_mem hA) (mem_insert_of_mem hB) hn)
      (fun A hA B hB => hcross A (mem_insert_of_mem hA) B (mem_insert_of_mem hB))
    have dis : Disjoint S M := by
      apply disjoint_left.mpr
      intro A ha ham
      obtain ⟨T, ht, hAT⟩ := mem_biUnion.mp ham
      have hne : S ≠ T := fun e => hn (e.symm ▸ ht)
      exact disjoint_left.mp (hd (mem_insert_self ..) (mem_insert_of_mem ht) hne) ha hAT
    have overlap := misses_inter_le (V := V) (r := r) (S := S) (T := M) q (by
      intro A ha B hb
      obtain ⟨T, ht, hBT⟩ := mem_biUnion.mp hb
      exact hcross S (mem_insert_self ..) T (mem_insert_of_mem ht)
        (fun e => hn (e.symm ▸ ht)) A ha B hBT)
    have hcount := card_union_add_card_inter (misses V r S) (misses V r M)
    have budget : M.card^2*q + S.card*M.card*q ≤ (S.card+M.card)^2*q := by
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    rw [sum_insert hn, biUnion_insert, id_eq]
    change _ ≤ (misses V r (S ∪ M)).card + (S ∪ M).card^2*q
    rw [misses_union, card_union_of_disjoint dis]
    change _ ≤ (misses V r M).card + M.card^2*q at old
    omega

end Tau4Covering
