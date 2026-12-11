module

public import Tau4Covering.RankConclusion

/-! # Attainment and the equality case at the extended rank threshold -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- The nonvacuous maximum statement associated with the rank-100 conclusion. -/
theorem attained_unique_from_100 (allRanks : ExtremalFrom 100) {n k : ℕ} (hk : 100 ≤ k) (hn : 3*k-2 ≤ n) :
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
  apply allRanks n k hk hn c F (fun _ h => hsize _ h)
    (fun _ ha _ hb => not_disjoint_iff_nonempty_inter.mpr (hint _ ha _ hb))
  intro D hD
  by_contra! hsmall
  obtain ⟨A,ha,hd⟩ := hcover D hsmall
  obtain ⟨x,hx,hxA⟩ := hD A ha
  exact disjoint_left.mp hd hx hxA

end Tau4Covering
