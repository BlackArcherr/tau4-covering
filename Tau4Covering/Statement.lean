module

public import Tau4Covering.Construction

/-! # The extremal question on the labelled ground set `Fin n` -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private theorem exists_marked {α : Type*} (S : Finset α) (h : 2 ≤ S.card) :
    ∃ B : Block α, B.pts = S := by
  obtain ⟨p, hp, q, hq, hn⟩ := one_lt_card.mp h
  exact ⟨⟨S, p, q, hp, hq, hn⟩, rfl⟩

/-- The FOT construction fits even at the boundary `n = 3*k-2`. -/
theorem exists_config {n k : ℕ} (hk : 3 ≤ k) (hn : 3*k-2 ≤ n) :
    Nonempty (Config (Fin n) k) := by
  classical
  let x : Fin n := ⟨0, by omega⟩
  let U := (univ : Finset (Fin n)).erase x
  have hc : U.card = n-1 := by simp [U, card_erase_of_mem]
  obtain ⟨X, hX, hx⟩ := exists_subset_card_eq (s := U) (n := k-1) (by omega)
  have hcY : (U \ X).card = U.card - X.card := card_sdiff_of_subset hX
  obtain ⟨Y, hY, hy⟩ := exists_subset_card_eq (s := U \ X) (n := k-1) (by omega)
  have hcZ : ((U \ X) \ Y).card = (U \ X).card - Y.card := card_sdiff_of_subset hY
  obtain ⟨Z, hZ, hz⟩ := exists_subset_card_eq (s := (U \ X) \ Y) (n := k-1) (by omega)
  obtain ⟨BX, rfl⟩ := exists_marked X (by omega)
  obtain ⟨BY, rfl⟩ := exists_marked Y (by omega)
  obtain ⟨BZ, rfl⟩ := exists_marked Z (by omega)
  have hZU : BZ.pts ⊆ U \ BX.pts := hZ.trans sdiff_subset
  exact ⟨{
    center := x, X := BX, Y := BY, Z := BZ
    xy := disjoint_sdiff.mono_right hY
    yz := disjoint_sdiff.mono_right hZ
    zx := (disjoint_sdiff.mono_right hZU).symm
    outside := ⟨(subset_erase.mp hX).2, (subset_erase.mp (hY.trans sdiff_subset)).2,
      (subset_erase.mp (hZU.trans sdiff_subset)).2⟩
    sizes := ⟨hx, hy, hz⟩ }⟩

/-- Two families differ only by a permutation of the entire ambient set. -/
def IsCopy {n : ℕ} (F G : Family (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), F = G.image (fun A => A.map σ.toEmbedding)

/-- The extremal inequality and its equality case, proved by `Tau4Covering.extremal`. -/
def ExtremalStatement : Prop :=
  ∀ (n k : ℕ), 1000 ≤ k → 3*k-2 ≤ n → ∀ (c : Config (Fin n) k) (F : Family (Fin n)),
    (F : Set (Finset (Fin n))).Sized k → (F : Set (Finset (Fin n))).Intersecting →
    CoverAtLeast F 4 →
    F.card ≤ c.family.card ∧ (F.card = c.family.card ↔ IsCopy F c.family)

/-- The reference family in the target statement exists and is admissible on `Fin n`. -/
theorem exists_admissible_C4 {n k : ℕ} (hk : 7 ≤ k) (hn : 3*k-2 ≤ n) :
    ∃ c : Config (Fin n) k, (c.family : Set (Finset (Fin n))).Sized k ∧
      (c.family : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast c.family 4 ∧
      ∃ D, D.card = 4 ∧ Covers c.family D := by
  obtain ⟨c⟩ := exists_config (by omega : 3 ≤ k) hn
  exact ⟨c, c.family_sized (by omega), c.family_properties hk (by simpa using hn)⟩

end Tau4Covering
