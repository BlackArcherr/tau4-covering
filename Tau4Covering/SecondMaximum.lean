module

public import Tau4Covering.StabilityExample

/-! # The attained second-extremum bounds of §9 and Appendix Д.4 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

def OffReference {n k : ℕ} (c : Config (Fin n) k) (F : Family (Fin n)) :=
  (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧
  CoverAtLeast F 4 ∧ ¬ContainedInCopy F c.family

/-- Among families outside all copies, an actual largest family exists.
Its deficit lies in the interval stated in Appendix Д.4. -/
theorem second_maximum_bounds {n k : ℕ} (hk : 1000≤k) (hn : 12*k≤n) (c : Config (Fin n) k) :
    let T := referenceTail (n-1-k) k
    let D₂ := boxCount (n-1-k-2) (k-3) [k-1]
    ∃ F : Family (Fin n), OffReference c F ∧ (∀ G, OffReference c G → G.card≤F.card) ∧
      T ≤ 2*(c.family.card-F.card) ∧ c.family.card-F.card ≤ D₂-1 ∧ D₂-1<T := by
  obtain ⟨E,sz,hi,cov,off,loss,less⟩ := stability_example (by omega : 8≤k) (by omega) c
  let C := (univ : Finset (Family (Fin n))).filter (OffReference c)
  have ex : E ∈ C := mem_filter.mpr ⟨mem_univ _,sz,hi,cov,off⟩
  obtain ⟨F,hF,m⟩ := exists_max_image C Finset.card ⟨E,ex⟩
  have q : OffReference c F := (mem_filter.mp hF).2
  have ge := m E ex
  have long := long_stability hk hn c F q.1 q.2.1 q.2.2.1 q.2.2.2
  have e := long_stability hk hn c E sz hi cov off
  exact ⟨F,q,fun G h => m G (mem_filter.mpr ⟨mem_univ _,h⟩),by omega,by omega,by omega⟩

end Tau4Covering
