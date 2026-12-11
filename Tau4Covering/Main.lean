module

public import Tau4Covering.CoreComparison
public import Tau4Covering.LinearTheorem

/-! # Extremality and uniqueness of the Frankl–Ota–Tokushige family -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- The Frankl–Ota–Tokushige family is the unique maximizer for k ≥ 1000
and n ≥ 3k-2, up to a permutation of the whole ground set. -/
theorem extremal : ExtremalStatement := by
  apply extremal_iff_classification.mpr
  intro n k hk hn c F hs hi ht hb
  by_cases short : n ≤ 12*k
  · obtain ⟨hu,he⟩ := linear_extremal hk hn short c F hs hi ht
    exact he.mp (Nat.le_antisymm hu hb)
  have long : 12*k ≤ n := by omega
  obtain ⟨x,M,hsub,hcrit,sz,inter,hsmall,hbudget,hslack⟩ := long_critical_budget hk long c F hs hi ht hb
  let V := (univ : Finset (Fin n)).erase x
  let v := n-1-k
  have hV : V.card=n-1 := by simp [V,card_erase_of_mem]
  have hv : 11*k-1 ≤ v := by dsimp [v]; omega
  have hout (A) (ha : A ∈ M) : x ∉ A := (mem_away.mp (hsub ha)).2
  have supp (A) (ha : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,hout A ha⟩
  obtain ⟨parts⟩ := long_three_parts V M hk (by omega) (fun _ h => sz h) supp hcrit.1 (by rwa [hV])
  obtain ⟨p⟩ := parts.ordered
  rcases compare_critical_core x M hk long p hcrit sz inter hout with h | h
  · obtain ⟨d,hx,he⟩ := h
    have bound := (long_budget_margins hk hv hsmall).1
    have core : d.core ⊆ away F d.center := by rwa [hx,he]
    have copy := d.isCopy c
    have eq := eq_of_core_contains d (by omega) F hs hi (copy.card_eq.trans_le hb) core (by rw [hx]; exact bound)
    exact eq ▸ copy
  · exfalso
    have hC := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
      (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
      (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hC
    rw [show n-1-2*k=v-k by dsimp [v]; omega] at hC
    change _ = _ + 3*referenceTail v k at hC
    have hT := reference_tail_eight hk hv
    have keep := choose_keep_half (a := v) (h := 1) (r := k-4) (by omega) (by omega) (by omega) (by omega)
    change 10*(away F x).card ≤ v.choose (k-4) at hsmall
    change _ + referenceTail v k ≤ _ + 3*referenceTail v k + 7*(v-1).choose (k-4) at h
    omega

/-- The maximum is attained for every admissible pair of parameters. This
version exhibits a four-point cover and uses the ordinary hitting-set
definition directly in the hypotheses on a competing family. -/
theorem attained_unique_maximum {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) :
    ∃ c : Config (Fin n) k,
      (c.family : Set (Finset (Fin n))).Sized k ∧
      (c.family : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast c.family 4 ∧
      (∃ D, D.card=4 ∧ Covers c.family D) ∧
      ∀ F : Family (Fin n), (∀ A ∈ F, A.card=k) →
        (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
        (∀ D : Finset (Fin n), D.card < 4 → ∃ A ∈ F, Disjoint D A) →
        F.card ≤ c.family.card ∧
          (F.card=c.family.card ↔ ∃ σ : Equiv.Perm (Fin n), F=c.family.image (fun A => A.map σ.toEmbedding)) := by
  obtain ⟨c,hs,hi,ht,hw⟩ := exists_admissible_C4 (by omega : 7 ≤ k) hn
  refine ⟨c,hs,hi,ht,hw,?_⟩
  intro F hsize hint hcover
  apply extremal n k hk hn c F (fun _ h => hsize _ h)
    (fun _ ha _ hb => not_disjoint_iff_nonempty_inter.mpr (hint _ ha _ hb))
  intro D hD
  by_contra! hsmall
  obtain ⟨A,ha,hd⟩ := hcover D hsmall
  obtain ⟨x,hx,hxA⟩ := hD A ha
  exact disjoint_left.mp hd hx hxA

end Tau4Covering
