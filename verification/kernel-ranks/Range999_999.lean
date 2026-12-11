import Certified999
import Tau4Covering.RankConclusion
open Tau4Covering Tau4Covering.WindowPoly
set_option maxRecDepth 262144
set_option Elab.async false

theorem range_999_999 : CertifiedRange 999 1 := ⟨certified_999,trivial⟩

theorem extremal_rank_999 {n : ℕ} (hn : 3*999-2≤n)
    (c : Config (Fin n) 999) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized 999)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) :
    F.card≤c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) :=
  extremal_between range_999_999 (by decide) (by decide) (by decide) hn c F sz hi cov
