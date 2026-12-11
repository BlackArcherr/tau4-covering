module

public import Tau4Covering.Loss
public import Tau4Covering.Rigidity
public import Tau4Covering.LinearSmallCore
public import Tau4Covering.LargeCore

/-! # Reduction for the linear range (Appendix B.2) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- The linear range reduces to excess loss for critical cores with fewer than
400 members. The small-core estimate is proved directly from EKR and Kruskal–Katona. -/
theorem linear_of_critical_loss {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n)
    (hmax : n ≤ 12*k) (c : Config (Fin n) k)
    (gap : ∀ (x : Fin n) (M : Family (Fin n)), M.card < 400 → Critical M 3 →
      (M : Set (Finset (Fin n))).Sized k → (M : Set (Finset (Fin n))).Intersecting →
      (∀ A ∈ M, x ∉ A) → (¬ ∃ d : Config (Fin n) k, d.center = x ∧ d.core = M) →
      2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1) ≤
        2000*(misses (univ.erase x) (k-1) M).card)
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (hb : c.family.card ≤ F.card) : IsCopy F c.family := by
  obtain ⟨x, hsmall⟩ := linear_small_core_direct hk hn hmax c F hs hi hb
  obtain ⟨M, hM, hc, hsize, hint, hbudget⟩ := competitive_critical_core c (by omega) F hs hi ht hb x
  obtain ⟨hU, hE⟩ := linear_budget_bounds hk hn hmax
  have hconfig : ∃ d : Config (Fin n) k, d.center = x ∧ d.core = M := by
    by_contra hnone
    have hout : ∀ A ∈ M, x ∉ A := fun _ ha => (mem_away.mp (hM ha)).2
    have hg : 2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1) ≤
        2000*(misses (univ.erase x) (k-1) M).card := by
      by_cases h : M.card < 400
      · exact gap x M h hc hsize hint hout hnone
      · exact large_critical_loss hk hn hmax c x M hc hsize hout (by omega)
    have hm := covers_add_misses (univ.erase x) (k-1) M
    have h₀ := covers_add_misses (univ.erase c.center) (k-1) c.core
    simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hm h₀
    omega
  obtain ⟨d, rfl, rfl⟩ := hconfig
  have hcopy := d.isCopy c
  have he := eq_of_core_contains d (by omega) F hs hi (hcopy.card_eq.trans_le hb) hM (by omega)
  exact he ▸ hcopy

end Tau4Covering
