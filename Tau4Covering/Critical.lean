module

public import Tau4Covering.ExtraEdge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Critical cores and their private transversals -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Every deletion admits a cover smaller than the threshold. -/
def Critical (M : Family α) (t : ℕ) : Prop :=
  CoverAtLeast M t ∧ ∀ A ∈ M, ¬ CoverAtLeast (M.erase A) t

theorem exists_critical_subset {G : Family α} {t : ℕ} (h : CoverAtLeast G t) :
    ∃ M ⊆ G, Critical M t := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases hm : ∀ A ∈ G, ¬ CoverAtLeast (G.erase A) t
    · exact ⟨G, Subset.rfl, h, hm⟩
    · push Not at hm
      obtain ⟨A, ha, hc⟩ := hm
      obtain ⟨M, hM, ht⟩ := ih _ (erase_ssubset ha) hc
      exact ⟨M, hM.trans (erase_subset ..), ht⟩

/-- After an edge is deleted a small cover can be chosen to avoid that edge
and to consist entirely of ground points. -/
theorem Critical.private_cover {V A : Finset α} {M : Family α} {t : ℕ}
    (h : Critical M (t+1)) (hV : ∀ E ∈ M, E ⊆ V) (ha : A ∈ M)
    (hroom : t ≤ (V \ A).card) :
    ∃ D, D ⊆ V \ A ∧ D.card = t ∧ Covers (M.erase A) D := by
  have hc := h.2 A ha
  unfold CoverAtLeast at hc
  push Not at hc
  obtain ⟨T, ht, htc⟩ := hc
  have hd : Disjoint T A := by
    by_contra hn
    obtain ⟨x, hx, hxa⟩ := not_disjoint_iff.mp hn
    have hh := h.1 T (by
      intro E he
      by_cases eq : E = A
      · exact ⟨x, hx, eq ▸ hxa⟩
      · exact ht E (mem_erase.mpr ⟨eq, he⟩))
    omega
  have hs : T ∩ V ⊆ V \ A := by
    intro x hx
    obtain ⟨hxT, hxV⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hxV, disjoint_left.mp hd hxT⟩
  have hn := card_le_card (inter_subset_left (s₁ := T) (s₂ := V))
  obtain ⟨D, hTD, hDV, hDc⟩ := exists_subsuperset_card_eq hs (by omega : (T ∩ V).card ≤ t) hroom
  refine ⟨D, hDV, hDc, ?_⟩
  intro E he
  obtain ⟨x, hxT, hxE⟩ := ht E he
  exact ⟨x, hTD (mem_inter.mpr ⟨hxT, hV E (mem_erase.mp he).2 hxE⟩), hxE⟩

/-- The non-transversals of a specified size. -/
noncomputable def misses (V : Finset α) (r : ℕ) (M : Family α) : Family α :=
  V.powersetCard r \ coversOf V r M

theorem covers_add_misses (V : Finset α) (r : ℕ) (M : Family α) :
    (coversOf V r M).card + (misses V r M).card = V.card.choose r := by
  have h : coversOf V r M ⊆ V.powersetCard r := filter_subset ..
  rw [misses, Nat.add_comm, card_sdiff_add_card_eq_card h, card_powersetCard]

/-- Lemma B.3 with denominators cleared, for an arbitrary critical threshold.
The private extensions assigned to different edges cannot coincide. -/
theorem Critical.count_private {V : Finset α} {M : Family α} {t k r : ℕ}
    (hc : Critical M (t+1)) (hV : ∀ A ∈ M, A ⊆ V) (hk : ∀ A ∈ M, A.card = k)
    (hroom : t ≤ V.card-k) (hr : t ≤ r) :
    M.card * (V.card-k-t).choose (r-t) ≤ (misses V r M).card := by
  classical
  have hw (i : {A // A ∈ M}) := hc.private_cover hV i.property
    (by simpa only [card_sdiff_of_subset (hV i i.property), hk i i.property] using hroom)
  choose D hd hcard hcov using hw
  let ext (i : {A // A ∈ M}) := ((V \ i.val).powersetCard r).filter (D i ⊆ ·)
  have he (i : {A // A ∈ M}) :
      (ext i).card = (V.card-k-t).choose (r-t) := by
    unfold ext
    rw [card_filter_powersetCard_subset _ _ _ (hd i) (by rwa [hcard i]),
      card_sdiff_of_subset (hV i i.property), hk i i.property, hcard i]
  have sub (i : {A // A ∈ M}) {P : Finset α} (hp : P ∈ ext i) :
      P ⊆ V \ i.val ∧ P.card = r ∧ D i ⊆ P := by
    obtain ⟨hw, hD⟩ := mem_filter.mp hp
    exact ⟨(mem_powersetCard.mp hw).1, (mem_powersetCard.mp hw).2, hD⟩
  have dis : (M.attach : Set {A // A ∈ M}).PairwiseDisjoint ext := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro P hi hj
    have hji : j.val ≠ i.val := fun h => hij (Subtype.ext h.symm)
    obtain ⟨x, hx, hxj⟩ := hcov i j.val (mem_erase.mpr ⟨hji, j.property⟩)
    exact (mem_sdiff.mp ((sub j hj).1 ((sub i hi).2.2 hx))).2 hxj
  have allsub : M.attach.biUnion ext ⊆ misses V r M := by
    intro P hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨hPV, hPr, _⟩ := sub i hi
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hPV.trans sdiff_subset, hPr⟩, ?_⟩
    intro hcP
    obtain ⟨x, hxP, hxi⟩ := (mem_coversOf.mp hcP).2.2 i.val i.property
    exact (mem_sdiff.mp (hPV hxP)).2 hxi
  have h := card_le_card allsub
  rwa [card_biUnion dis, sum_const_nat (fun i _ => he i), card_attach] at h

end Tau4Covering
