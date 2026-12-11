module

public import Tau4Covering.LinearTheorem

/-! # The quantitative stability theorem in the linear range -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- A competitor is contained in an ambient permutation of the reference family. -/
def ContainedInCopy {n : ℕ} (F G : Family (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), F ⊆ relabel σ G

/-- The linear branch of Theorem У. The factor 2500 expresses the gap
0.0004 U without rounding natural cardinalities. -/
theorem linear_stability {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (hnc : ¬ ContainedInCopy F c.family) :
    2500*F.card + (n-1-k).choose (k-1) ≤ 2500*c.family.card := by
  by_contra! hnear
  obtain ⟨x,hsmall⟩ := linear_near_small_core hk hn hmax c F hs hi (by omega)
  let G := away F x
  let V := (univ : Finset (Fin n)).erase x
  have hr : k-1+1=k := by omega
  have sized : (F : Set (Finset (Fin n))).Sized (k-1+1) := by rwa [hr]
  have contained := subset_star_away (x := x) (V := univ) (fun _ _ => subset_univ _) sized hi
  change F ⊆ star univ x (k-1) G at contained
  have hsG : (G : Set (Finset (Fin n))).Sized k := fun _ h => hs (mem_away.mp h).1
  have hout : ∀ A ∈ G, x ∉ A := fun _ h => (mem_away.mp h).2
  obtain ⟨M,hM,hcrit⟩ := exists_critical_subset (coverAtLeast_away (x := x) ht)
  have sizeM : (M : Set (Finset (Fin n))).Sized k := fun _ h => hsG (hM h)
  have intM : (M : Set (Finset (Fin n))).Intersecting :=
    fun _ h _ h' => hi (mem_away.mp (hM h)).1 (mem_away.mp (hM h')).1
  have outM : ∀ A ∈ M, x ∉ A := fun _ h => hout _ (hM h)
  obtain ⟨hU,_⟩ := linear_stability_size_bounds hk hn hmax
  change G.card < _ at hsmall
  have hu := card_le_card contained
  rw [card_star _ _ _ _ hout] at hu
  change F.card ≤ G.card+(coversOf V (k-1) G).card at hu
  have hcnt (d : Config (Fin n) k) : d.family.card =
      6 + (coversOf (univ.erase d.center) (k-1) d.core).card := by
    rw [Config.family,card_star _ _ _ _ (fun _ => d.outside_core),d.card_core]
  obtain ⟨d,hx,he⟩ : ∃ d : Config (Fin n) k, d.center=x ∧ d.core=M := by
    by_contra hnone
    have gap : 2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1) ≤
          2000*(misses V (k-1) M).card := by
      by_cases hm : M.card < 400
      · exact linear_critical_gap hk hn hmax c x M hm hcrit sizeM intM outM hnone
      · exact large_critical_loss hk hn hmax c x M hcrit sizeM outM (by omega)
    have h₁ := covers_add_misses V (k-1) M
    have h₂ := covers_add_misses (univ.erase c.center) (k-1) c.core
    have hv : V.card=n-1 := by simp [V,card_erase_of_mem]
    rw [hv] at h₁
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h₂
    have hmono := card_le_card (coversOf_antitone (V := V) (r := k-1) hM)
    change (coversOf V (k-1) G).card ≤ _ at hmono
    rw [hcnt c] at hnear
    omega
  obtain ⟨σ,_,_,hσ⟩ := c.exists_relabel d
  apply hnc
  refine ⟨σ,?_⟩
  rw [hσ]
  have hcore : d.core ⊆ G := he ▸ hM
  suffices G = d.core by simpa only [Config.family,hx,← this] using contained
  by_contra hnG
  have loss := d.extra_edge_loss (by omega) G (ssubset_of_subset_of_ne hcore (Ne.symm hnG)) hsG
    (by simpa only [hx] using hout)
  rw [hx] at loss
  change (coversOf V (k-1) G).card + (n-1-k-3).choose (k-4) ≤ (coversOf V (k-1) d.core).card at loss
  have h₃ := (linear_cluster_numbers hk hn hmax).2.2.2.2.1
  change (n-1-k).choose (k-1) ≤ 1728*(n-1-k-3).choose (k-4) at h₃
  have same := (d.isCopy c).card_eq
  rw [hcnt d,hx] at same
  change 6+(coversOf V (k-1) d.core).card = c.family.card at same
  omega

end Tau4Covering
