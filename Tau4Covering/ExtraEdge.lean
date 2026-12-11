module

public import Tau4Covering.Statement

/-! # The loss caused by an extra core edge (Fact F2) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
theorem coversOf_antitone {V : Finset α} {r : ℕ} {S T : Family α} (h : S ⊆ T) :
    coversOf V r T ⊆ coversOf V r S := by
  intro D hD
  obtain ⟨hs, hc, hcov⟩ := mem_coversOf.mp hD
  exact mem_coversOf.mpr ⟨hs, hc, fun A hA => hcov A (h hA)⟩

/-- Each extension of a private cover counts towards the loss of transversals. -/
theorem cover_loss_of_witness {V A D : Finset α} {r : ℕ} {S T : Family α}
    (hst : S ⊆ T) (ha : A ∈ T) (hAV : A ⊆ V) (hD : D ⊆ V \ A)
    (hDr : D.card ≤ r) (hc : Covers S D) :
    (coversOf V r T).card + ((V.card - A.card - D.card).choose (r-D.card)) ≤
      (coversOf V r S).card := by
  let W := V \ A
  let E := (W.powersetCard r).filter (D ⊆ ·)
  have he : E ⊆ coversOf V r S \ coversOf V r T := by
    intro P hP
    obtain ⟨hw, hDP⟩ := mem_filter.mp hP
    obtain ⟨hpw, hpr⟩ := mem_powersetCard.mp hw
    refine mem_sdiff.mpr ⟨mem_coversOf.mpr ⟨hpw.trans sdiff_subset, hpr, ?_⟩, ?_⟩
    · intro B hb
      obtain ⟨x, hxd, hxb⟩ := hc B hb
      exact ⟨x, hDP hxd, hxb⟩
    · intro h
      obtain ⟨x, hxp, hxa⟩ := (mem_coversOf.mp h).2.2 _ ha
      exact (mem_sdiff.mp (hpw hxp)).2 hxa
  have hn := card_le_card he
  have hcard : E.card = (V.card-A.card-D.card).choose (r-D.card) := by
    rw [show E.card = _ from card_filter_powersetCard_subset D W r hD hDr,
      show W.card = V.card-A.card from card_sdiff_of_subset hAV]
  rw [hcard] at hn
  have := card_sdiff_add_card_eq_card (coversOf_antitone (V := V) (r := r) hst)
  omega

namespace Config

private theorem covers_cycle_rotate (X Y Z : Block α) (D : Finset α) :
    Covers (edges X Y ∪ edges Y Z ∪ edges Z X) D ↔
    Covers (edges Y Z ∪ edges Z X ∪ edges X Y) D := by
  simp only [covers_union]; tauto

private theorem witness_full_block {k : ℕ} (X Y Z : Block α) (x : α) (A : Finset α)
    (hk : 3 ≤ k) (hA : A.card = k) (hs : X.pts ⊆ A) (hx : X.pts.card = k-1)
    (hz : Z.pts.card = k-1) (hxy : Disjoint X.pts Y.pts) (hyz : Disjoint Y.pts Z.pts)
    (hzx : Disjoint Z.pts X.pts) (hout : x ∉ Y.pts ∧ x ∉ Z.pts) (he : A ∉ edges X Y) :
    ∃ D, D.card = 3 ∧ x ∉ D ∧ Disjoint D A ∧
      Covers (edges X Y ∪ edges Y Z ∪ edges Z X) D := by
  have absent (y : α) (hy : y ∈ Y.pts) (hne : A ≠ insert y X.pts) : y ∉ A := by
    intro hya
    have hc : (insert y X.pts).card = k := by
      rw [card_insert_of_notMem (fun hyx => disjoint_left.mp hxy hyx hy), hx]; omega
    exact hne (eq_of_subset_of_card_le (insert_subset hya hs) (by omega)).symm
  have hp := absent Y.p Y.hp (fun heq => he (by simp [edges, heq]))
  have hq := absent Y.q Y.hq (fun heq => he (by simp [edges, heq]))
  have hZ : ¬ Z.pts ⊆ A := by
    intro hzA
    have h := card_le_card (union_subset hs hzA)
    rw [card_union_of_disjoint hzx.symm, hx, hz, hA] at h; omega
  obtain ⟨z, hzZ, hzA⟩ := not_subset.mp hZ
  have hpz : Y.p ≠ z := fun e => disjoint_left.mp hyz Y.hp (e ▸ hzZ)
  have hqz : Y.q ≠ z := fun e => disjoint_left.mp hyz Y.hq (e ▸ hzZ)
  let D : Finset α := {Y.p, Y.q, z}
  refine ⟨D, card_triple_eq_three_iff.mpr ⟨Y.ne, hpz, hqz⟩, ?_, ?_, ?_⟩
  · have hxp : x ≠ Y.p := fun h => hout.1 (h ▸ Y.hp)
    have hxq : x ≠ Y.q := fun h => hout.1 (h ▸ Y.hq)
    have hxz : x ≠ z := fun h => hout.2 (h ▸ hzZ)
    simp [D, hxp, hxq, hxz]
  · apply disjoint_left.mpr
    intro y hy
    simp only [D, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  · simp only [covers_union, covers_edges]
    exact ⟨⟨Or.inr ⟨by simp [D], by simp [D]⟩, Or.inl ⟨_, by simp [D], Y.hp⟩⟩,
      Or.inl ⟨_, by simp [D], hzZ⟩⟩

/-- Each k-set outside the six-edge core misses a three-point cover of the core. -/
theorem witness_extra_edge {k : ℕ} (c : Config α k) (hk : 3 ≤ k) (A : Finset α)
    (hAc : A.card = k) (hA : A ∉ c.core) :
    ∃ D, D.card = 3 ∧ c.center ∉ D ∧ Disjoint D A ∧ Covers c.core D := by
  obtain ⟨ox, oy, oz⟩ := c.outside
  obtain ⟨sx, sy, sz⟩ := c.sizes
  simp only [core, mem_union, not_or] at hA
  by_cases hx : c.X.pts ⊆ A
  · exact witness_full_block _ _ _ _ _ hk hAc hx sx sz c.xy c.yz c.zx ⟨oy, oz⟩ hA.1.1
  by_cases hy : c.Y.pts ⊆ A
  · obtain ⟨D, hd, ho, ha, hc⟩ := witness_full_block _ _ _ _ _ hk hAc hy sy sx
      c.yz c.zx c.xy ⟨oz, ox⟩ hA.1.2
    exact ⟨D, hd, ho, ha, (covers_cycle_rotate _ _ _ _).mpr hc⟩
  by_cases hz : c.Z.pts ⊆ A
  · obtain ⟨D, hd, ho, ha, hc⟩ := witness_full_block _ _ _ _ _ hk hAc hz sz sy
      c.zx c.xy c.yz ⟨ox, oy⟩ hA.2
    exact ⟨D, hd, ho, ha, (covers_cycle_rotate _ _ _ _).mp hc⟩
  obtain ⟨x, hX, hxa⟩ := not_subset.mp hx
  obtain ⟨y, hY, hya⟩ := not_subset.mp hy
  obtain ⟨z, hZ, hza⟩ := not_subset.mp hz
  have hxy : x ≠ y := fun e => disjoint_left.mp c.xy hX (e ▸ hY)
  have hyz : y ≠ z := fun e => disjoint_left.mp c.yz hY (e ▸ hZ)
  have hxz : x ≠ z := fun e => disjoint_left.mp c.zx.symm hX (e ▸ hZ)
  let D : Finset α := {x,y,z}
  refine ⟨D, card_triple_eq_three_iff.mpr ⟨hxy, hxz, hyz⟩, ?_, ?_, ?_⟩
  · have h1 : c.center ≠ x := fun h => ox (h ▸ hX)
    have h2 : c.center ≠ y := fun h => oy (h ▸ hY)
    have h3 : c.center ≠ z := fun h => oz (h ▸ hZ)
    simp [D, h1, h2, h3]
  · apply disjoint_left.mpr
    intro e he
    simp only [D, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> assumption
  · simp only [core, covers_union, covers_edges]
    exact ⟨⟨Or.inl ⟨x, by simp [D], hX⟩, Or.inl ⟨y, by simp [D], hY⟩⟩,
      Or.inl ⟨z, by simp [D], hZ⟩⟩

/-- Fact F2, in additive form so that natural subtraction cannot truncate the loss. -/
theorem extra_edge_loss {n k : ℕ} (c : Config (Fin n) k) (hk : 4 ≤ k)
    (G : Family (Fin n)) (hsub : c.core ⊂ G) (hsize : (G : Set (Finset (Fin n))).Sized k)
    (hout : ∀ A ∈ G, c.center ∉ A) :
    (coversOf (univ.erase c.center) (k-1) G).card + (n-1-k-3).choose (k-4) ≤
      (coversOf (univ.erase c.center) (k-1) c.core).card := by
  obtain ⟨A, hAG, hAC⟩ := (ssubset_iff_of_subset hsub.subset).mp hsub
  obtain ⟨D, hc, hx, hd, hcov⟩ := c.witness_extra_edge (by omega) A (hsize hAG) hAC
  have hA : A ⊆ univ.erase c.center := subset_erase.mpr ⟨subset_univ _, hout A hAG⟩
  have hD : D ⊆ univ.erase c.center \ A := by
    intro y hy
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => hx (h ▸ hy), mem_univ _⟩,
      disjoint_left.mp hd hy⟩
  have h := cover_loss_of_witness (r := k-1) hsub.subset hAG hA hD (by omega) hcov
  simpa only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, hsize hAG, hc,
    show k-1-3 = k-4 by omega] using h

end Config

end Tau4Covering
