module

public import Tau4Covering.Main
public import Tau4Covering.KernelReplay

/-! # The extremal statement with a variable lower rank -/

@[expose] public section

namespace Tau4Covering
open WindowPoly

def ExtremalFrom (lower : ℕ) : Prop :=
  ∀ (n k : ℕ), lower ≤ k → 3*k-2 ≤ n → ∀ (c : Config (Fin n) k) (F : Family (Fin n)),
    (F : Set (Finset (Fin n))).Sized k → (F : Set (Finset (Fin n))).Intersecting → CoverAtLeast F 4 →
    F.card ≤ c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family)

/-- The immediate extremal conclusion of a checked finite rank interval. -/
theorem extremal_between {lo count n k : ℕ} (table : CertifiedRange lo count) (hk : 100≤k)
    (left : lo≤k) (right : k<lo+count) (hn : 3*k-2≤n) (c : Config (Fin n) k) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (cov : CoverAtLeast F 4) :
    F.card≤c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) :=
  rank_extremal_from_cells hk hn (cellsFor k) (certified_member table left right) c F sz hi cov

theorem from_certified_range (table : CertifiedRange 100 900) : ExtremalFrom 100 := by
  intro n k hk hn c F sz hi cov
  by_cases large : 1000 ≤ k
  · exact extremal n k large hn c F sz hi cov
  · exact rank_extremal_from_cells hk hn (cellsFor k) (certified_member table hk (by omega)) c F sz hi cov

end Tau4Covering
