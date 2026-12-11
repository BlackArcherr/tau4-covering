module

public import Tau4Covering.Star
public import Mathlib.Data.Fintype.Card

/-! # The Frankl–Ota–Tokushige family -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- A block with two distinguished points. -/
structure Block (α : Type*) where
  pts : Finset α
  p : α
  q : α
  hp : p ∈ pts
  hq : q ∈ pts
  ne : p ≠ q

/-- A realization of the FOT configuration on the ambient type. -/
structure Config (α : Type*) [DecidableEq α] (k : ℕ) where
  center : α
  X : Block α
  Y : Block α
  Z : Block α
  xy : Disjoint X.pts Y.pts
  yz : Disjoint Y.pts Z.pts
  zx : Disjoint Z.pts X.pts
  outside : center ∉ X.pts ∧ center ∉ Y.pts ∧ center ∉ Z.pts
  sizes : X.pts.card = k - 1 ∧ Y.pts.card = k - 1 ∧ Z.pts.card = k - 1

variable {k : ℕ}

namespace Config

/-- The two edges formed from one block and the marked points of its successor. -/
def edges (X Y : Block α) : Family α := {insert Y.p X.pts, insert Y.q X.pts}

/-- Each block is augmented by each marked point of its cyclic successor. -/
def core (c : Config α k) : Family α :=
  edges c.X c.Y ∪ edges c.Y c.Z ∪ edges c.Z c.X

/-- The family consisting of the six core edges and their full star. -/
noncomputable def family [Fintype α] (c : Config α k) : Family α :=
  star univ c.center (k-1) c.core

theorem covers_edges {D : Finset α} (X Y : Block α) :
    Covers (edges X Y) D ↔ (∃ x ∈ D, x ∈ X.pts) ∨ (Y.p ∈ D ∧ Y.q ∈ D) := by
  have hh (y : α) : (∃ x ∈ D, x ∈ insert y X.pts) ↔ y ∈ D ∨ ∃ x ∈ D, x ∈ X.pts := by
    simp only [mem_insert]; grind
  have pair : Covers (edges X Y) D ↔ (∃ x ∈ D, x ∈ insert Y.p X.pts) ∧
      (∃ x ∈ D, x ∈ insert Y.q X.pts) := by
    simp [Covers, edges]
  rw [pair, hh, hh]
  by_cases h : ∃ x ∈ D, x ∈ X.pts <;> simp [h]

theorem covers_union (S T : Family α) (D : Finset α) :
    Covers (S ∪ T) D ↔ Covers S D ∧ Covers T D := by
  simp [Covers, or_imp, forall_and]

private theorem three_le {D : Finset α} {a b d : α} (ha : a ∈ D) (hb : b ∈ D) (hd : d ∈ D)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : 3 ≤ D.card := by
  have hs : {a,b,d} ⊆ D := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have hc := card_le_card hs
  rwa [card_triple_eq_three_iff.mpr ⟨hab, had, hbd⟩] at hc

omit [DecidableEq α] in
private theorem sep {S T : Finset α} {a b : α} (h : Disjoint S T)
    (ha : a ∈ S) (hb : b ∈ T) : a ≠ b :=
  fun eq => disjoint_left.mp h ha (eq ▸ hb)

private theorem two_marks_and_hit {D : Finset α} {Y Z : Block α} (h : Disjoint Y.pts Z.pts)
    (hy : Y.p ∈ D ∧ Y.q ∈ D) (hz : ∃ z ∈ D, z ∈ Z.pts) : 3 ≤ D.card := by
  obtain ⟨z, hzD, hzZ⟩ := hz
  exact three_le hy.1 hy.2 hzD Y.ne (sep h Y.hp hzZ) (sep h Y.hq hzZ)

theorem core_coverAtLeast (c : Config α k) : CoverAtLeast c.core 3 := by
  intro D hD
  simp only [core, covers_union, covers_edges] at hD
  obtain ⟨⟨hx, hy⟩, hz⟩ := hD
  by_cases dx : ∃ a ∈ D, a ∈ c.X.pts
  · by_cases dy : ∃ a ∈ D, a ∈ c.Y.pts
    · rcases hz with dz | pair
      · obtain ⟨a, ha, hax⟩ := dx
        obtain ⟨b, hb, hby⟩ := dy
        obtain ⟨d, hd, hdz⟩ := dz
        exact three_le ha hb hd (sep c.xy hax hby) (sep c.zx.symm hax hdz) (sep c.yz hby hdz)
      · exact two_marks_and_hit c.xy pair dy
    · exact two_marks_and_hit c.zx (hy.resolve_left dy) dx
  · have noPair : ¬ (c.X.p ∈ D ∧ c.X.q ∈ D) := fun h => dx ⟨_, h.1, c.X.hp⟩
    exact two_marks_and_hit c.yz (hx.resolve_left dx) (hz.resolve_right noPair)

private theorem hits_others (X Y Z : Block α) {y : α} (hy : y ∈ Y.pts) :
    Covers (edges X Y ∪ edges Y Z ∪ edges Z X) (insert y X.pts) := by
  simp only [covers_union, covers_edges]
  exact ⟨⟨Or.inl ⟨_, mem_insert_of_mem X.hp, X.hp⟩, Or.inl ⟨_, mem_insert_self .., hy⟩⟩,
    Or.inr ⟨mem_insert_of_mem X.hp, mem_insert_of_mem X.hq⟩⟩

theorem core_intersecting (c : Config α k) : (c.core : Set (Finset α)).Intersecting := by
  intro A hA B hB
  have cycle (X Y Z : Block α) (h : A ∈ edges X Y) :
      Covers (edges X Y ∪ edges Y Z ∪ edges Z X) A := by
    rcases (show A = insert Y.p X.pts ∨ A = insert Y.q X.pts by simpa [edges] using h) with rfl | rfl
    · exact hits_others _ _ _ Y.hp
    · exact hits_others _ _ _ Y.hq
  have hcov : Covers c.core A := by
    change A ∈ c.core at hA
    rcases (show (A ∈ edges c.X c.Y ∨ A ∈ edges c.Y c.Z) ∨ A ∈ edges c.Z c.X by
      simpa only [core, mem_union] using hA) with ((h | h) | h)
    · exact cycle _ _ _ h
    · simpa [core, union_assoc, union_comm, union_left_comm] using cycle _ _ c.X h
    · simpa [core, union_assoc, union_comm, union_left_comm] using cycle _ _ c.Y h
  obtain ⟨a, ha, hb⟩ := hcov B hB
  exact not_disjoint_iff.mpr ⟨a, ha, hb⟩

theorem outside_core (c : Config α k) {A : Finset α} (hA : A ∈ c.core) : c.center ∉ A := by
  obtain ⟨hx, hy, hz⟩ := c.outside
  have marks (B : Block α) (h : c.center ∉ B.pts) :
      c.center ≠ B.p ∧ c.center ≠ B.q := ⟨fun e => h (e ▸ B.hp), fun e => h (e ▸ B.hq)⟩
  have := marks c.X hx
  have := marks c.Y hy
  have := marks c.Z hz
  simp only [core, edges, mem_union, mem_insert, mem_singleton] at hA
  grind

theorem core_sized (c : Config α k) (hk : 1 ≤ k) : (c.core : Set (Finset α)).Sized k := by
  intro A hA
  have pairSize (X Y : Block α) (hd : Disjoint X.pts Y.pts) (hc : X.pts.card = k-1)
      (h : A ∈ edges X Y) : A.card = k := by
    rcases (show A = insert Y.p X.pts ∨ A = insert Y.q X.pts by simpa [edges] using h) with rfl | rfl
    · rw [card_insert_of_notMem (fun hp => disjoint_left.mp hd hp Y.hp), hc]; omega
    · rw [card_insert_of_notMem (fun hq => disjoint_left.mp hd hq Y.hq), hc]; omega
  change A ∈ c.core at hA
  simp only [core, mem_union] at hA
  rcases hA with ((h | h) | h)
  · exact pairSize _ _ c.xy c.sizes.1 h
  · exact pairSize _ _ c.yz c.sizes.2.1 h
  · exact pairSize _ _ c.zx c.sizes.2.2 h

private theorem card_edges (X Y : Block α) (h : Disjoint X.pts Y.pts) :
    (edges X Y).card = 2 := by
  apply card_pair
  intro he
  have hp : Y.p ∈ insert Y.q X.pts := he ▸ mem_insert_self Y.p X.pts
  exact (mem_insert.mp hp).elim Y.ne (fun hy => disjoint_left.mp h hy Y.hp)

private theorem disjoint_edges (X Y S T : Block α) (h : Disjoint X.pts Y.pts) :
    Disjoint (edges X S) (edges Y T) := by
  apply disjoint_left.mpr
  intro A hX hY
  have hs : X.pts ⊆ A := by
    rcases (show A = insert S.p X.pts ∨ A = insert S.q X.pts by simpa [edges] using hX)
      with rfl | rfl <;> exact subset_insert ..
  have impossible (z : α) (he : A = insert z Y.pts) : False := by
    have forced {a : α} (ha : a ∈ X.pts) : a = z :=
      (mem_insert.mp (he ▸ hs ha)).resolve_right (disjoint_left.mp h ha)
    exact X.ne ((forced X.hp).trans (forced X.hq).symm)
  rcases (show A = insert T.p Y.pts ∨ A = insert T.q Y.pts by simpa [edges] using hY) with h | h
  · exact impossible _ h
  · exact impossible _ h

theorem card_core (c : Config α k) : c.core.card = 6 := by
  unfold core
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨disjoint_edges _ _ _ _ c.zx.symm, disjoint_edges _ _ _ _ c.yz⟩),
    card_union_of_disjoint (disjoint_edges _ _ _ _ c.xy),
    card_edges _ _ c.xy, card_edges _ _ c.yz, card_edges _ _ c.zx]

theorem family_sized [Fintype α] (c : Config α k) (hk : 1 ≤ k) :
    (c.family : Set (Finset α)).Sized k := by
  have h : k-1+1 = k := by omega
  have hg : (c.core : Set (Finset α)).Sized (k-1+1) := by rw [h]; exact c.core_sized hk
  have hs := sized_star (V := univ) (x := c.center) hg
  simpa only [family, h] using hs

/-- Fact F0 for the explicit FOT construction, including a four-point cover. -/
theorem family_properties [Fintype α] (c : Config α k) (hk : 7 ≤ k)
    (hn : 3*k-2 ≤ Fintype.card α) :
    (c.family : Set (Finset α)).Intersecting ∧ CoverAtLeast c.family 4 ∧
      ∃ D, D.card = 4 ∧ Covers c.family D := by
  refine ⟨intersecting_star c.core_intersecting, ?_, ?_⟩
  · apply coverAtLeast_star (t := 3)
    · exact fun A hA => subset_erase.mpr ⟨subset_univ _, c.outside_core hA⟩
    · intro A hA
      rw [c.core_sized (by omega) hA]; omega
    · rw [c.card_core]; omega
    · rw [card_univ]; omega
    · exact c.core_coverAtLeast
  · let T : Finset α := {c.X.p, c.Y.p, c.Z.p}
    have hc : Covers c.core T := by
      simp only [core, covers_union, covers_edges]
      exact ⟨⟨Or.inl ⟨_, by simp [T], c.X.hp⟩, Or.inl ⟨_, by simp [T], c.Y.hp⟩⟩,
        Or.inl ⟨_, by simp [T], c.Z.hp⟩⟩
    have hc3 : T.card = 3 := card_triple_eq_three_iff.mpr
      ⟨sep c.xy c.X.hp c.Y.hp, sep c.zx.symm c.X.hp c.Z.hp, sep c.yz c.Y.hp c.Z.hp⟩
    have hnT : c.center ∉ T := by
      obtain ⟨hx, hy, hz⟩ := c.outside
      have h1 : c.center ≠ c.X.p := fun he => hx (he ▸ c.X.hp)
      have h2 : c.center ≠ c.Y.p := fun he => hy (he ▸ c.Y.hp)
      have h3 : c.center ≠ c.Z.p := fun he => hz (he ▸ c.Z.hp)
      simp [T, h1, h2, h3]
    exact ⟨insert c.center T, by rw [card_insert_of_notMem hnT, hc3], covers_star hc⟩

end Config

end Tau4Covering
