module

public import Tau4Covering.LargeCore

/-! # Exact and lower loss counts for triples of uniform edges (B.7) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Pascal's identity for the decreasing sequence of avoidance counts, including
the tail beyond the available ground. -/
theorem avoidCount_step (b r j : ℕ) (hr : 2 ≤ r) :
    (b-j).choose r = (b-(j+1)).choose r + (b-(j+1)).choose (r-1) := by
  by_cases h : j < b
  · have hh := Nat.choose_succ_succ' (b-(j+1)) (r-1)
    rw [show b-(j+1)+1 = b-j by omega, show r-1+1 = r by omega] at hh
    omega
  · simp [show b-j = 0 by omega, show b-(j+1) = 0 by omega,
      Nat.choose_eq_zero_of_lt (show 0 < r by omega),
      Nat.choose_eq_zero_of_lt (show 0 < r-1 by omega)]

private theorem shifts_convex (b r : ℕ) (hr : 2 ≤ r) (x y : ℕ) (hx : 1 ≤ x) (hy : 2 ≤ y) :
    (b-x).choose r + 2*(b-y).choose r + (b-3).choose r ≤
      (b-1).choose r + 2*(b-2).choose r + (b-(x+y)).choose r := by
  let q (j : ℕ) : ℤ := (b-j).choose r
  let H (i j : ℕ) := q (i+j)-q i-2*q j
  have monotoneX (i j : ℕ) : H i j ≤ H (i+1) j := by
    have h₁ := avoidCount_step b r i hr
    have h₂ := avoidCount_step b r (i+j) hr
    have hm := Nat.choose_le_choose (r-1) (show b-(i+j+1) ≤ b-(i+1) by omega)
    simp only [H, q, show i+1+j = i+j+1 by omega]
    omega
  have monotoneY (i j : ℕ) : H i j ≤ H i (j+1) := by
    have h₁ := avoidCount_step b r j hr
    have h₂ := avoidCount_step b r (i+j) hr
    have hm := Nat.choose_le_choose (r-1) (show b-(i+j+1) ≤ b-(j+1) by omega)
    simp only [H, q, show i+(j+1) = i+j+1 by omega]
    omega
  have h := (monotone_nat_of_le_succ (fun i => monotoneX i 2) hx).trans
    (monotone_nat_of_le_succ (monotoneY x) hy)
  simp only [H, q, Nat.reduceAdd] at h
  omega

theorem card_triple_union (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h₁ := card_union_add_card_inter A B
  have h₂ := card_union_add_card_inter (A ∪ B) C
  have h₃ := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [union_inter_distrib_right] at h₂
  have heq : A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C := by ext; simp
  rw [heq] at h₃
  omega

/-- B.7 with integer counts. The distances from A to B and C are the two
smallest pairwise distances, and the second is at least two. -/
theorem three_edge_loss {V A B C : Finset α} {k r : ℕ} (hr : 3 ≤ r)
    (hA : A ⊆ V) (hB : B ⊆ V) (hC : C ⊆ V)
    (ha : A.card = k) (hb : B.card = k) (hc : C.card = k)
    (hd₁ : 1 ≤ (B \ A).card) (hd₂ : 2 ≤ (C \ A).card)
    (hd₃ : (C \ A).card ≤ (C \ B).card) :
    3*(V.card-k).choose r + (V.card-k-3).choose (r-2) ≤
      (misses V r {A,B,C}).card + 2*(V.card-k-1).choose r := by
  let b := V.card-k
  let E (A : Finset α) := (V \ A).powersetCard r
  have pair {X Y : Finset α} (hs : X ⊆ V) (ht : Y ⊆ V) (hx : X.card = k) :
      (E X ∩ E Y).card = (b-(Y \ X).card).choose r := by
    unfold E b
    rw [avoiding_inter, card_powersetCard, card_sdiff_of_subset (union_subset hs ht),
      union_comm X Y, ← card_sdiff_add_card Y X, hx]
    congr 1; omega
  have htriple : (b-((B \ A).card+(C \ A).card)).choose r ≤ (E A ∩ E B ∩ E C).card := by
    unfold E b
    rw [avoiding_inter, avoiding_inter, card_powersetCard, card_sdiff_of_subset (union_subset (union_subset hA hB) hC)]
    apply Nat.choose_le_choose
    have hd := card_le_card (show C \ (A ∪ B) ⊆ C \ A by intro x hx; grind)
    have h₁ := card_sdiff_add_card B A
    have h₂ := card_sdiff_add_card C (A ∪ B)
    rw [union_comm B A] at h₁
    rw [union_comm C (A ∪ B)] at h₂
    omega
  have hu {X : Finset α} (hs : X ⊆ V) (hx : X.card = k) : (E X).card = b.choose r := by
    simp [E, card_sdiff_of_subset hs, hx, b]
  have hsum := card_triple_union (E A) (E B) (E C)
  rw [pair hA hB ha, pair hA hC ha, pair hB hC hb, hu hA ha, hu hB hb, hu hC hc] at hsum
  have hM : misses V r {A,B,C} = E A ∪ E B ∪ E C := by
    simp [misses_eq_biUnion, E, union_assoc]
  have hdiff := shifts_convex b r (by omega) _ _ hd₁ hd₂
  have hlast := Nat.choose_le_choose r (show b-(C \ B).card ≤ b-(C \ A).card by omega)
  have h₁ := avoidCount_step b r 1 (by omega)
  have h₂ := avoidCount_step b r 2 (by omega)
  have h₃ := avoidCount_step b (r-1) 2 (by omega)
  rw [show r-1-1 = r-2 by omega] at h₃
  simp only [Nat.reduceAdd] at h₁ h₂ h₃
  rw [hM]
  change 3*b.choose r + (b-3).choose (r-2) ≤ _ + 2*(b-1).choose r
  omega

end Tau4Covering
