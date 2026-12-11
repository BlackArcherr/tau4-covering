module

public import Tau4Covering.FewEdges
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-! # Edge counts on a ground of at most twice the edge size (Appendices В and Г) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Count incidences with the complement of an edge by its two coordinates. -/
theorem sum_away_card (V : Finset α) (F : Family α) {k : ℕ}
    (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k) :
    (∑ x ∈ V, (away F x).card) = F.card * (V.card-k) := by
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := V)
    (fun (A : Finset α) x => x ∉ A)
  have hc (A) (h : A ∈ F) : (V.bipartiteAbove (fun (B : Finset α) x => x ∉ B) A).card = V.card-k := by
    have e : V.bipartiteAbove (fun (B : Finset α) x => x ∉ B) A = V \
      A := by ext; simp [bipartiteAbove]
    rw [e,card_sdiff_of_subset (sub A h),size h]
  rw [sum_const_nat hc] at count
  exact count.symm

/-- Lemma В.1(a), including the lower bounds on the support of five or six edges. -/
theorem support_three_cover (V : Finset α) (F : Family α) {k : ℕ}
    (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F 3) :
    5 ≤ F.card ∧ 3*V.card ≤ F.card*(V.card-k) := by
  refine ⟨at_least_five hi ht,?_⟩
  have h := sum_le_sum (s := V) (f := fun _ => 3) (g := fun x => (away F x).card)
    (fun x _ => three_away_of_intersecting hi ht x)
  simpa only [sum_const_nat (fun _ _ => rfl),sum_away_card V F sub size,Nat.mul_comm 3] using h

/-- Deleting a maximum-degree point from a uniform family on at most 2k
points discards at least half the edges. -/
private theorem half_away (V : Finset α) (F : Family α) {k : ℕ}
    (hv : V.Nonempty) (room : V.card ≤ 2*k) (sub : ∀ A ∈ F, A ⊆ V)
    (size : (F : Set (Finset α)).Sized k) :
    ∃ x ∈ V, 2*(away F x).card ≤ F.card := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image V (fun y => (away F y).card) hv
  refine ⟨x,hx,?_⟩
  have h := sum_le_sum (f := fun _ => (away F x).card) (g := fun y => (away F y).card) hmin
  rw [sum_const_nat (fun _ _ => rfl),sum_away_card V F sub size] at h
  apply Nat.le_of_mul_le_mul_left (c := V.card) _ (card_pos.mpr hv)
  calc
    _ = 2*(V.card*(away F x).card) := by ring
    _ ≤ 2*(F.card*(V.card-k)) := Nat.mul_le_mul_left _ h
    _ = (2*(V.card-k))*F.card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- Proposition Г.1. On at most 2k points an intersecting k-uniform family
with covering number at least t ≥ 4 has strictly more than 3 · 2^(t−2) edges. -/
theorem exponential_core_lower (V : Finset α) {k t : ℕ} (ht₀ : 4 ≤ t) (room : V.card ≤ 2*k)
    (F : Family α) (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F t) :
    3*2^(t-2) < F.card := by
  have ground_nonempty {V : Finset α} {G : Family α} (inside : ∀ A ∈ G, A ⊆ V)
      (inter : (G : Set (Finset α)).Intersecting) (cov : CoverAtLeast G 3) : V.Nonempty := by
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < G.card from (by have := at_least_five inter cov; omega))
    obtain ⟨a,ha,_⟩ := not_disjoint_iff.mp (inter hA hA)
    exact ⟨a,inside A hA ha⟩
  induction t, ht₀ using Nat.le_induction generalizing V F with
  | base =>
    have hv := ground_nonempty sub hi (fun D hD => le_trans (by decide : 3 ≤ 4) (ht D hD))
    obtain ⟨x,hx,hhalf⟩ := half_away V F hv room sub size
    let G := away F x
    have inG : G ⊆ F := fun _ h => (mem_away.mp h).1
    have inside (B) (h : B ∈ G) : B ⊆ V.erase x := subset_erase.mpr ⟨sub B (inG h),(mem_away.mp h).2⟩
    have sup := (support_three_cover (V.erase x) G inside (fun _ h => size (inG h))
      (fun _ h _ h' => hi (inG h) (inG h')) (coverAtLeast_away ht)).2
    rw [card_erase_of_mem hx] at sup
    have hh : 6 < G.card := by
      by_contra! h
      have hh := sup.trans (Nat.mul_le_mul_right _ h)
      have nv := card_pos.mpr hv
      have gne := at_least_five (fun _ h _ h' => hi (inG h) (inG h')) (coverAtLeast_away ht)
      obtain ⟨B,hB⟩ := card_pos.mp (by omega : 0 < G.card)
      have room' := card_le_card (inside B hB)
      rw [size (inG hB),card_erase_of_mem hx] at room'
      omega
    change 2*G.card ≤ F.card at hhalf
    simpa using (show 12 < F.card by omega)
  | succ t h₀ ih =>
    have hv := ground_nonempty sub hi (fun D hD => le_trans (by omega : 3 ≤ t+1) (ht D hD))
    obtain ⟨x,_,hhalf⟩ := half_away V F hv room sub size
    let G := away F x
    have incl : G ⊆ F := fun _ h => (mem_away.mp h).1
    have hG := coverAtLeast_away (x := x) ht
    have iG : (G : Set (Finset α)).Intersecting := fun _ h _ h' => hi (incl h) (incl h')
    have h := ih V room G (fun E h => sub E (incl h)) (fun _ h => size (incl h)) iG hG
    rw [show t+1-2=t-2+1 by omega,pow_succ]
    change 2*G.card ≤ F.card at hhalf
    omega

end Tau4Covering
