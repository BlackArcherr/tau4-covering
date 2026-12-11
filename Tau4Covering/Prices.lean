module

public import Tau4Covering.FewEdges
public import Tau4Covering.ClusterNumbers

/-! # Loss bounds used to compare partitions with three or four clusters -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def UnitPair (S : Family α) : Prop := ∃ A B, S = {A,B} ∧ distance A B = 1

/-- All estimates refer to the same ground, uniform rank and cover size. -/
structure ClusterPrices (S : Family α) (m loss U W E₂ E₃ : ℕ) (starTriple : Prop) : Prop where
  base : U ≤ loss
  pair : 2 ≤ S.card → U+W ≤ loss
  notUnit : 2 ≤ S.card → ¬UnitPair S → U+W+E₂ ≤ loss
  triple : 3 ≤ S.card → U+W+E₂ ≤ loss
  beyondStar : 3 ≤ S.card → ¬starTriple → U+2*W ≤ loss
  four : 4 ≤ S.card → U+2*W+E₃ ≤ loss
  fivePair : m = 5 → 2 ≤ S.card → 2*U+3*W+2*E₃ ≤ 2*loss
  sixTriple : m = 6 → 3 ≤ S.card → U+2*W+E₃ ≤ loss

theorem cluster_prices_general {n k : ℕ} (hk : 4 ≤ k) (hn : 3*k-2 ≤ n)
    (x : Fin n) (M S : Family (Fin n)) (hi : (M : Set (Finset (Fin n))).Intersecting)
    (ht : Critical M 3) (hs : (M : Set (Finset (Fin n))).Sized k)
    (hout : ∀ A ∈ M, x ∉ A) (hSM : S ⊆ M) (hS : S.Nonempty) :
    let V := (univ : Finset (Fin n)).erase x
    let b := n-1-k
    let r := k-1
    ClusterPrices S M.card (misses V r S).card (b.choose r) ((b-1).choose (r-1))
      ((b-2).choose (r-2)) ((b-3).choose (r-3)) (S.card = 3 ∧ k ≤ (heart V S).card+1) := by
  dsimp only
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let E₂ := (b-2).choose (r-2)
  let E₃ := (b-3).choose (r-3)
  let L := (misses V r S).card
  change ClusterPrices S M.card L U W E₂ E₃ _
  have sub (A) (ha : A ∈ S) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,hout _ (hSM ha)⟩
  have size (A) (ha : A ∈ S) : A.card = k := hs (hSM ha)
  have hv : V.card-k = b := by simp [V,b,card_erase_of_mem]
  have hr : 3 ≤ r := by dsimp [r]; omega
  have hroom : 3 ≤ V.card-k := by dsimp [b] at hv; omega
  obtain ⟨e₂,e₃,e₄⟩ := local_cluster_order (b := b) hr (by dsimp [b,r]; omega)
  change E₂ ≤ (b-2).choose (r-1) at e₂
  change E₃ ≤ (b-3).choose (r-2) at e₃
  change E₃ ≤ (b-3).choose (r-1) at e₄
  have q₀ := avoidCount_step b r 0 (by omega)
  simp only [Nat.sub_zero,Nat.zero_add] at q₀
  change U = (b-1).choose r + W at q₀
  have q₁ := avoidCount_step b r 1 (by omega)
  have q₂ := avoidCount_step b r 2 (by omega)
  have w₁ := avoidCount_step b (r-1) 1 (by omega)
  simp only [Nat.reduceAdd] at q₁ q₂ w₁
  rw [show r-1-1 = r-2 by omega] at w₁
  change W = (b-2).choose (r-1) + E₂ at w₁
  have price (A B : Finset (Fin n)) (ha : A ∈ S) (hb : B ∈ S) :
      2*U ≤ L + (b-distance A B).choose r := by
    have hh := pair_loss_identity (r := r) (sub _ ha) (sub _ hb) (size _ ha) (size _ hb)
    rw [hv] at hh
    have incl : {A,B} ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
    exact hh.ge.trans (Nat.add_le_add_right (card_le_card (misses_mono incl)) _)
  have htriple (hc : 3 ≤ S.card) : U+W+E₂ ≤ L := by
    simpa only [hv] using three_loss_lower sub size (by omega : 2 ≤ r) (by omega) hc
  have hfour (hc : 4 ≤ S.card) : U+2*W+E₃ ≤ L := by
    have hh := four_edge_loss ht hSM sub size hc hr hroom
    rw [hv] at hh
    change 3*U + E₃ ≤ L + 2*(b-1).choose r at hh
    omega
  refine ⟨?_,?_,?_,htriple,?_,hfour,?_,?_⟩
  · obtain ⟨A,ha⟩ := hS
    have hh : (V \ A).powersetCard r ⊆ misses V r S := by
      rw [misses_eq_biUnion]; exact subset_biUnion_of_mem (fun A => (V \ A).powersetCard r) ha
    simpa only [card_powersetCard,card_sdiff_of_subset (sub _ ha),size _ ha,hv] using card_le_card hh
  · intro hc
    simpa only [hv] using pair_loss_lower sub size (by omega : 2 ≤ r) hc
  · intro hc hnU
    by_cases h3 : 3 ≤ S.card
    · exact htriple h3
    obtain ⟨A,B,hne,he⟩ := card_eq_two.mp (by omega : S.card=2)
    have ha : A ∈ S := by simp [he]
    have hb : B ∈ S := by simp [he]
    have hp := price A B ha hb
    have pos := distance_pos ((size _ ha).trans (size _ hb).symm) hne
    have hne1 : distance A B ≠ 1 := fun h => hnU ⟨A,B,he,h⟩
    have hd : 2 ≤ distance A B := lt_of_le_of_ne pos hne1.symm
    have hmon := Nat.choose_le_choose r (Nat.sub_le_sub_left hd b)
    omega
  · intro hc hstar
    by_cases h4 : 4 ≤ S.card
    · have := hfour h4; omega
    have hh := nonstar_triple sub size (by omega : S.card=3) hr (by by_contra! h; exact hstar ⟨by omega,h⟩)
    rw [hv] at hh
    change 3*U ≤ L + 2*(b-1).choose r at hh
    omega
  · intro hm hc
    obtain ⟨A,ha,B,hb,hne⟩ := one_lt_card.mp hc
    have hp := price _ _ ha hb
    have hd := five_edges_far hi ht.1 hm (hSM ha) (hSM hb) hne
    have hmon := Nat.choose_le_choose r (by omega : b-distance A B ≤ b-3)
    omega
  · intro hm hc
    by_cases h4 : 4 ≤ S.card
    · exact hfour h4
    obtain ⟨A,B,C,he,hab,hac,hbc,h₁,h₂⟩ := sort_triple (by omega : S.card=3) size
    have ha : A ∈ S := by simp [he]
    have hb : B ∈ S := by simp [he]
    have hC : C ∈ S := by simp [he]
    have hpos := distance_pos ((size _ ha).trans (size _ hb).symm) hab
    have htwo : 2 ≤ distance A C := by
      by_contra! h
      exact six_edges_no_middle hi ht.1 hm (sub _ ha) (hSM ha) (hSM hb) (hSM hC) hab hac hbc
        ((size _ ha).trans (size _ hb).symm) ((size _ ha).trans (size _ hC).symm)
        (by rw [size _ ha]; omega) (by omega) (by omega)
    have hh := three_edge_loss hr (sub _ ha) (sub _ hb) (sub _ hC)
      (size _ ha) (size _ hb) (size _ hC) hpos htwo h₂
    rw [← he,hv] at hh
    change 3*U + (b-3).choose (r-2) ≤ L + 2*(b-1).choose r at hh
    omega

theorem cluster_prices {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (_hmax : n ≤ 12*k)
    (x : Fin n) (M S : Family (Fin n)) (hi : (M : Set (Finset (Fin n))).Intersecting)
    (ht : Critical M 3) (hs : (M : Set (Finset (Fin n))).Sized k)
    (hout : ∀ A ∈ M, x ∉ A) (hSM : S ⊆ M) (hS : S.Nonempty) :
    let V := (univ : Finset (Fin n)).erase x
    let b := n-1-k
    let r := k-1
    ClusterPrices S M.card (misses V r S).card (b.choose r) ((b-1).choose (r-1))
      ((b-2).choose (r-2)) ((b-3).choose (r-3)) (S.card = 3 ∧ k ≤ (heart V S).card+1) :=
  cluster_prices_general (by omega) hn x M S hi ht hs hout hSM hS

end Tau4Covering
