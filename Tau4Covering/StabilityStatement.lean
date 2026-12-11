module

public import Tau4Covering.Paper

/-! # The complete stability statement, retaining both bounds at n = 12k -/

@[expose] public section
namespace Tau4Covering
open Finset

/-- All losses are written additively. The example is admissible and lies
outside every copy, just like the competitors in the universal assertion. -/
theorem sharp_stability {n k : ℕ} (hk : 1000≤k) (hn : 3*k-2≤n) (c : Config (Fin n) k) :
    let b := n-1-k
    let T := (b-1).choose (k-3) - (b-k).choose (k-3)
    let U := b.choose (k-1)
    let D₂ := (b-2).choose (k-3) - (b-k-1).choose (k-3)
    (∀ F, OffReference c F →
      (n≤12*k → 10000*F.card+7*U ≤ 10000*c.family.card) ∧
      (12*k≤n → 2*F.card+T ≤ 2*c.family.card) ∧
      1250*F.card+T ≤ 1250*c.family.card) ∧
    ∃ E, OffReference c E ∧ E.card+D₂=c.family.card+1 ∧ c.family.card<E.card+T := by
  dsimp only
  constructor
  · intro F h
    obtain ⟨sz,i,t,off⟩ := h
    exact ⟨fun hi => linear_stability_700 hk hn hi c F sz i t off,
      fun lo => long_stability hk lo c F sz i t off, (stability hk hn c F sz i t off).2⟩
  · obtain ⟨E,sz,i,t,off,count,loss⟩ := stability_example (by omega : 8≤k) hn c
    rw [box_single _ _ _ (by omega),show n-1-k-2-(k-1)=n-1-k-k-1 by omega] at count
    exact ⟨E,⟨sz,i,t,off⟩,count,loss⟩

end Tau4Covering
