module

public import Tau4Covering.PartitionCases

/-! # The extremal theorem in the linear range -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- Lemma B.12 at the precision required for extremality. -/
theorem linear_critical_gap {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (hm : M.card < 400)
    (hc : Critical M 3) (hs : (M : Set (Finset (Fin n))).Sized k)
    (hi : (M : Set (Finset (Fin n))).Intersecting) (hout : ∀ A ∈ M, x ∉ A)
    (hnc : ¬ ∃ d : Config (Fin n) k, d.center=x ∧ d.core=M) :
    2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1) ≤
      2000*(misses (univ.erase x) (k-1) M).card := by
  by_contra! hsmall
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let E₂ := (b-2).choose (r-2)
  let E₃ := (b-3).choose (r-3)
  let L (S : Family (Fin n)) := (misses V r S).card
  let Star (S : Family (Fin n)) := S.card=3 ∧ k ≤ (heart V S).card+1
  obtain ⟨hU,_,hW,h₂,h₃,_⟩ := linear_cluster_numbers hk hn hmax
  change 0 < U at hU
  change 1000*(2*W) ≤ 1001*U at hW
  change U ≤ 144*E₂ at h₂
  change U ≤ 1728*E₃ at h₃
  obtain ⟨C,hC,hdis,hcases,hheart,_hsep,hbudget⟩ := few_clusters hk hn hmax c x M hc.1 hs hout hm hsmall
  change 50000*(∑ S ∈ C, L S) < 50000*(3*U+3*W)+26*U at hbudget
  have P (S : Family (Fin n)) (hh : S ∈ C) : ClusterPrices S M.card (L S) U W E₂ E₃ (Star S) :=
    cluster_prices hk hn hmax x M S hi hc hs hout (fun _ ha => hC ▸ mem_biUnion.mpr ⟨S,hh,ha⟩)
      (hheart S hh).1.nonempty
  have nonempty (S) (hh : S ∈ C) : 0 < S.card := card_pos.mpr (hheart S hh).1.nonempty
  have cards := card_biUnion hdis
  rw [hC] at cards
  rcases hcases with h3 | h4
  · obtain ⟨S,T,R,hEq,hST,hSR,hTR,sortS,sortT⟩ := sorted_clusters_three C h3
    subst C
    have ns : S ∉ ({T,R} : Finset _) := by simp [hST,hSR]
    have nt : T ∉ ({R} : Finset _) := by simp [hTR]
    simp only [sum_insert ns,sum_insert nt,sum_singleton,id_eq] at cards hbudget
    have he : S ∪ T ∪ R = M := by simpa [union_assoc] using hC
    have hI : ((S ∪ T ∪ R : Family (Fin n)) : Set (Finset (Fin n))).Intersecting := by rwa [he]
    have hCrit : Critical (S ∪ T ∪ R) 3 := by rwa [he]
    have hsz (A) (hA : A ∈ S ∪ T ∪ R) : A.card=k := hs (he ▸ hA)
    have ho (A) (hA : A ∈ S ∪ T ∪ R) : x ∉ A := hout A (he ▸ hA)
    have hV (A) (hA : A ∈ S ∪ T ∪ R) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,ho A hA⟩
    have hearts (J) (hj : J ∈ ({S,T,R} : Finset _)) := (hheart J hj).2
    have sing := not_two_singletons hI hCrit.1 (hearts R (by simp)) hV
    have stars := not_single_two_stars (by omega : 2 ≤ k) S T R hI hCrit.1 hsz hV hearts
    obtain ⟨s,t,r⟩ := prices_three S T R M.card U W E₂ E₃ (L S) (L T) (L R)
      (Star S) (Star T) (Star R) (P S (by simp)) (P T (by simp)) (P R (by simp))
      (nonempty S (by simp)) hU h₂ h₃ sortS sortT (by simpa [Nat.add_assoc] using cards)
      sing stars (by simpa [Nat.add_assoc] using hbudget)
    obtain ⟨d,hx,hd⟩ := unit_pairs_core x S T R hI hCrit hsz ho hearts s t r
    exact hnc ⟨d,hx,hd.trans he⟩
  · obtain ⟨A,B,S,T,hEq,ha,hb,hst,o₁,o₂,o₃⟩ := sorted_clusters_four C h4
    subst C
    have hnS : S ∉ ({T} : Finset _) := by simp [hst]
    simp only [sum_insert ha,sum_insert hb,sum_insert hnS,sum_singleton,id_eq] at cards hbudget
    exact prices_four A B S T M.card U W E₂ E₃ (L A) (L B) (L S) (L T)
      (Star A) (Star B) (Star S) (Star T) (P A (by simp)) (P B (by simp)) (P S (by simp))
      (P T (by simp)) (nonempty A (by simp)) hU hW h₂ (by simpa [Nat.add_assoc] using cards)
      (at_least_five hi hc.1) o₁ o₂ o₃ (by simpa [Nat.add_assoc] using hbudget)

/-- Theorem B. For k ≥ 1000 and 3k-2 ≤ n ≤ 12k, the FOT family is the
unique maximizer, up to a permutation of the entire ambient set. -/
theorem linear_extremal {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) :
    F.card ≤ c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) := by
  by_cases hb : c.family.card ≤ F.card
  · have h := linear_of_critical_loss hk hn hmax c (linear_critical_gap hk hn hmax c) F hs hi ht hb
    exact ⟨h.card_eq.le,fun _ => h,IsCopy.card_eq⟩
  · exact ⟨by omega,fun he => False.elim (hb he.ge),IsCopy.card_eq⟩

end Tau4Covering
