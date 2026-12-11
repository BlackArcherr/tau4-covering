module

public import Tau4Covering.Critical
public import Tau4Covering.Relabel

/-! # Reduction of the extremal problem to critical cores -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {n k : ℕ}

/-- A competitive family whose small core contains the six FOT edges is
exactly their full star completion. This is the last step of both parameter ranges. -/
theorem eq_of_core_contains (c : Config (Fin n) k) (hk : 4 ≤ k)
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting)
    (hbig : c.family.card ≤ F.card) (hcore : c.core ⊆ away F c.center)
    (hsmall : (away F c.center).card < (n-1-k-3).choose (k-4) + 6) :
    F = c.family := by
  let G := away F c.center
  let V := (univ : Finset (Fin n)).erase c.center
  have hr : k-1+1 = k := by omega
  have hsub : F ⊆ star univ c.center (k-1) G :=
    subset_star_away (fun _ _ => subset_univ _) (by rwa [hr]) hi
  have haway : ∀ A ∈ G, c.center ∉ A := fun _ h => (mem_away.mp h).2
  have hsize : (G : Set (Finset (Fin n))).Sized k := fun _ h => hs (mem_away.mp h).1
  have equal : G = c.core := by
    by_contra hn
    have hl := c.extra_edge_loss hk G (ssubset_of_subset_of_ne hcore (Ne.symm hn)) hsize haway
    have hu := card_le_card hsub
    rw [card_star _ _ _ _ haway] at hu
    have hb := hbig
    rw [Config.family, card_star _ _ _ _ (fun _ => c.outside_core), c.card_core] at hb
    change G.card < _ at hsmall
    omega
  exact eq_of_subset_of_card_le (by simpa only [equal, Config.family] using hsub) hbig

/-- At the centre of any competitive family there is a critical subcore with
at least the requisite number of transversals (Lemma 4.2, before subtracting
from the common reference count). -/
theorem competitive_critical_core (c : Config (Fin n) k) (hk : 1 ≤ k)
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (hbig : c.family.card ≤ F.card) (x : Fin n) :
    ∃ M ⊆ away F x, Critical M 3 ∧ (M : Set (Finset (Fin n))).Sized k ∧
      (M : Set (Finset (Fin n))).Intersecting ∧
      6 + (coversOf (univ.erase c.center) (k-1) c.core).card ≤
        (away F x).card + (coversOf (univ.erase x) (k-1) M).card := by
  obtain ⟨hl, hu⟩ := core_reduction (V := univ) (x := x) (r := k-1)
    (fun _ _ => subset_univ _) (by rwa [show k-1+1 = k by omega]) hi ht
  obtain ⟨M, hM, hc⟩ := exists_critical_subset hl
  have hMF : M ⊆ F := fun _ ha => (mem_away.mp (hM ha)).1
  refine ⟨M, hM, hc, fun _ ha => hs (hMF ha), fun _ ha _ hb => hi (hMF ha) (hMF hb), ?_⟩
  have hb := hbig
  rw [Config.family, card_star _ _ _ _ (fun _ => c.outside_core), c.card_core] at hb
  exact hb.trans (hu.trans (Nat.add_le_add_left (card_le_card (coversOf_antitone hM)) _))

/-- The same extremal statement can be proved by classifying families of size
at least that of the construction. -/
theorem extremal_iff_classification : ExtremalStatement ↔
    ∀ (n k : ℕ), 1000 ≤ k → 3*k-2 ≤ n → ∀ (c : Config (Fin n) k) (F : Family (Fin n)),
      (F : Set (Finset (Fin n))).Sized k → (F : Set (Finset (Fin n))).Intersecting →
      CoverAtLeast F 4 → c.family.card ≤ F.card → IsCopy F c.family := by
  constructor
  · intro h n k hk hn c F hs hi ht hb
    obtain ⟨hu, he⟩ := h n k hk hn c F hs hi ht
    exact he.mp (Nat.le_antisymm hu hb)
  · intro h n k hk hn c F hs hi ht
    by_cases hb : c.family.card ≤ F.card
    · have hcopy := h n k hk hn c F hs hi ht hb
      exact ⟨hcopy.card_eq.le, fun _ => hcopy, IsCopy.card_eq⟩
    · exact ⟨by omega, fun he => False.elim (hb he.ge), IsCopy.card_eq⟩

end Tau4Covering
