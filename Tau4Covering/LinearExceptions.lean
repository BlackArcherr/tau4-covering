module

public import Tau4Covering.LinearReduction
public import Tau4Covering.Clusters
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Structure of a putative counterexample in the linear range -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Choosing one point in every nonempty cluster heart covers the whole family. -/
theorem cluster_count_of_hearts (V : Finset α) (C : Finset (Family α)) {t : ℕ}
    (ht : CoverAtLeast (C.biUnion id) t) (h : ∀ S ∈ C, (heart V S).Nonempty) : t ≤ C.card := by
  classical
  choose f hf using fun i : {S // S ∈ C} => h i.val i.property
  let D := C.attach.image f
  have hc : Covers (C.biUnion id) D := by
    intro E hE
    obtain ⟨S,hs,he⟩ := mem_biUnion.mp hE
    let i : {S // S ∈ C} := ⟨S,hs⟩
    exact ⟨f i,mem_image_of_mem f (mem_attach _ i),heart_subset he (hf i)⟩
  exact (ht D hc).trans (card_image_le.trans_eq (card_attach ..))

private theorem theta_upper {b r : ℕ} (hr : 999 ≤ r) (hb : 2*r-1 ≤ b) :
    100*(b-1).choose (r-1) ≤ 51*b.choose r := by
  have h := Nat.add_one_mul_choose_eq (b-1) (r-1)
  rw [show b-1+1 = b by omega, show r-1+1 = r by omega] at h
  apply Nat.le_of_mul_le_mul_right (c := b) _ (by omega)
  calc
    _ = 100*(b*(b-1).choose (r-1)) := by ac_rfl
    _ = b.choose r * (100*r) := by rw [h]; ac_rfl
    _ ≤ b.choose r * (51*b) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl

/-- Only three or four clusters, all with nonempty hearts, can stay below
the loss gap required in B.2. -/
theorem few_clusters {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (ht : CoverAtLeast M 3)
    (hs : (M : Set (Finset (Fin n))).Sized k) (hout : ∀ A ∈ M, x ∉ A)
    (hm : M.card < 400)
    (small : 2000*(misses (univ.erase x) (k-1) M).card <
      2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1)) :
    ∃ C : Finset (Family (Fin n)), C.biUnion id = M ∧ (C : Set (Family (Fin n))).PairwiseDisjoint id ∧
      (C.card = 3 ∨ C.card = 4) ∧ (∀ S ∈ C, Linked 250 S ∧ (heart (univ.erase x) S).Nonempty) ∧
      (∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ A ∈ S, ∀ B ∈ T, 250 < (A \ B).card) ∧
      50000*(∑ S ∈ C, (misses (univ.erase x) (k-1) S).card) <
        50000*(3*(n-1-k).choose (k-1)+3*(n-1-k-1).choose (k-2)) + 26*(n-1-k).choose (k-1) := by
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let loss (S : Family (Fin n)) := (misses V r S).card
  let L₀ := (misses (univ.erase c.center) r c.core).card
  have hv : V.card = n-1 := by simp [V,card_erase_of_mem]
  have sub {A} (hA : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,hout _ hA⟩
  have pos : 0 < U := Nat.choose_pos (by dsimp [r,b]; omega)
  have theta := theta_upper (b := b) (r := r) (by dsimp [r]; omega) (by dsimp [b,r]; omega)
  have h₀ := c.misses_upper (by omega)
  change L₀ ≤ 3*(U + (b-1).choose (r-1)) at h₀
  change 2000*loss M < 2000*L₀ + U at small
  have upper : 2000*loss M < 9061*U := by omega
  obtain ⟨C,hC,hd,hL,hsep⟩ := exists_clusters M 250 hs
  have rel {S} (h : S ∈ C) : S ⊆ M := fun A ha => hC ▸ mem_biUnion.mpr ⟨S,h,ha⟩
  have hsum := cluster_loss_le (V := V) (r := r) C ((b-251).choose r) hd (by
    intro S hS T hT hn A hA B hB
    rw [avoiding_pair_card _ (sub (rel hS hA)) (sub (rel hT hB)), hs (rel hS hA), hv]
    exact Nat.choose_le_choose _ (by have := hsep T hT S hS hn.symm B hB A hA; dsimp [b]; omega))
  rw [hC] at hsum
  change ∑ S ∈ C, loss S ≤ loss M + M.card^2*(b-251).choose r at hsum
  have hq := far_overlap hk hmax
  change 10^10*(b-251).choose r ≤ U at hq
  have hε : 50000*(M.card^2*(b-251).choose r) ≤ U := by
    have hh := Nat.pow_le_pow_left (show M.card ≤ 400 by omega) 2
    have hh' : 50000*M.card^2 ≤ 10^10 := by omega
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hh').trans hq
  have baseline (S) (hS : S ∈ C) : U ≤ loss S := by
    obtain ⟨E,he⟩ := (hL _ hS).nonempty
    have incl : (V \ E).powersetCard r ⊆ misses V r S := by
      rw [misses_eq_biUnion]
      exact subset_biUnion_of_mem (fun A => (V \ A).powersetCard r) he
    simpa [U,b,loss,card_sdiff_of_subset (sub (rel hS he)),hv,hs (rel hS he)] using card_le_card incl
  have htot := Finset.sum_le_sum baseline
  rw [sum_const_nat (fun _ _ => rfl)] at htot
  have high : C.card ≤ 4 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right U (show 5 ≤ C.card by omega)
    omega
  have hnear := avoidance_decay (b := b) (r := r) (by dsimp [r]; omega)
    (by dsimp [r,b]; omega) 250
  have hclose : 10*(b-250).choose r ≤ U := by
    apply Nat.le_of_mul_le_mul_left (c := 91^250) _ (by decide)
    calc
      _ = (10*91^250)*(b-250).choose r := by ac_rfl
      _ ≤ 100^250*(b-250).choose r := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hnear
  have hearts (S) (hS : S ∈ C) : (heart V S).Nonempty := by
    by_contra! he
    have hh := (hL _ hS).heart_loss (r := r) (by dsimp [r]; omega)
      (fun A ha => sub (rel hS ha)) (fun A ha => hs (rel hS ha))
    rw [he,card_empty,Nat.sub_zero,hv] at hh
    change 250*U + k*(U-(b-250).choose r) ≤ 250*loss S at hh
    have hk' := Nat.mul_le_mul_right (U-(b-250).choose r) hk
    have mon : loss S ≤ loss M := card_le_card (misses_mono (rel hS))
    omega
  have lower := cluster_count_of_hearts V C (hC.symm ▸ ht) hearts
  have budget : 50000*(∑ S ∈ C, loss S) < 50000*(3*U+3*(b-1).choose (r-1))+26*U := by omega
  exact ⟨C,hC,hd,by omega,fun S h => ⟨hL S h,hearts S h⟩,hsep,budget⟩

end Tau4Covering
