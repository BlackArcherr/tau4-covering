import Certified100
import Tau4Covering.RankConclusion
open Tau4Covering Tau4Covering.WindowPoly
set_option maxRecDepth 262144
set_option Elab.async false

theorem range_100_100 : CertifiedRange 100 1 := ⟨certified_100,trivial⟩

theorem extremal_rank_100 {n : ℕ} (hn : 3*100-2≤n)
    (c : Config (Fin n) 100) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized 100)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) :
    F.card≤c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) :=
  extremal_between range_100_100 (by decide) (by decide) (by decide) hn c F sz hi cov
