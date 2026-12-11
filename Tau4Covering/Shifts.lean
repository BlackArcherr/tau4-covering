module

public import Tau4Covering.Shadow
public import Mathlib.Combinatorics.SetFamily.Compression.UV

/-! # Single-point shifts of intersecting families -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical FinsetFamily

variable {α : Type*} [DecidableEq α]

/-- Intersection size at least t, including when both edges are the same. -/
def IntersectsAtLeast (t : ℕ) (F : Family α) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, t ≤ (A ∩ B).card

theorem intersects_one {F : Family α} :
    IntersectsAtLeast 1 F ↔ (F : Set (Finset α)).Intersecting := by
  constructor
  · intro h A hA B hB
    exact not_disjoint_iff_nonempty_inter.mpr (card_pos.mp (h A hA B hB))
  · intro h A hA B hB
    exact card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (h hA hB))

def exchange (i j : α) (A : Finset α) := A.map (Equiv.swap i j).toEmbedding

@[simp] theorem mem_exchange {i j a : α} {A : Finset α} :
    a ∈ exchange i j A ↔ Equiv.swap i j a ∈ A := mem_map_equiv

@[simp] theorem exchange_twice (i j : α) (A : Finset α) :
    exchange i j (exchange i j A) = A := by ext; simp

@[simp] theorem card_exchange (i j : α) (A : Finset α) : (exchange i j A).card = A.card := card_map ..

private theorem exchange_inter (i j : α) (A B : Finset α) :
    exchange i j (A ∩ B) = exchange i j A ∩ exchange i j B := map_inter ..

theorem exchange_eq_insert {i j : α} {A : Finset α} (hi : i ∉ A) (hj : j ∈ A) :
    exchange i j A = insert i (A.erase j) := by
  ext x
  simp only [mem_exchange,Equiv.swap_apply_def,mem_insert,mem_erase]
  split_ifs <;> grind

private theorem compress_singletons (i j : α) (A : Finset α) :
    UV.compress {i} {j} A = if i ∉ A ∧ j ∈ A then exchange i j A else A := by
  rw [UV.compress]
  simp only [disjoint_singleton_left,singleton_subset_iff]
  split_ifs with h
  · rw [exchange_eq_insert h.1 h.2]
    ext x; simp; grind
  · rfl

/-- The standard UV compression moving j to i, with occupied targets retained. -/
def shift (i j : α) (F : Family α) : Family α := UV.compression {i} {j} F

def moves (i j : α) (F : Family α) (A : Finset α) : Prop :=
  i ∉ A ∧ j ∈ A ∧ exchange i j A ∉ F

noncomputable def shiftedEdge (i j : α) (F : Family α) (A : Finset α) : Finset α :=
  if moves i j F A then exchange i j A else A

theorem shift_as_image (i j : α) (F : Family α) : shift i j F = F.image (shiftedEdge i j F) := by
  ext A
  simp only [shift,UV.mem_compression,compress_singletons,mem_image]
  constructor
  · rintro (⟨ha,hc⟩ | ⟨hn,B,hB,hBA⟩)
    · refine ⟨A,ha,?_⟩
      simp only [shiftedEdge,moves]; split_ifs <;> grind
    · refine ⟨B,hB,?_⟩
      simp only [shiftedEdge,moves]; split_ifs <;> grind
  · rintro ⟨B,hB,rfl⟩
    by_cases h : moves i j F B
    · rw [shiftedEdge,ite_eq_left h]
      exact Or.inr ⟨h.2.2,B,hB,ite_eq_left ⟨h.1,h.2.1⟩⟩
    · rw [shiftedEdge,ite_eq_right h]
      refine Or.inl ⟨hB,?_⟩
      split_ifs <;> unfold moves at h <;> grind

theorem shift_size (i j : α) {F : Family α} {k : ℕ} (h : (F : Set (Finset α)).Sized k) :
    (shift i j F : Set (Finset α)).Sized k := h.uvCompression (by simp)

theorem shift_card (i j : α) (F : Family α) : (shift i j F).card = F.card := UV.card_compression ..

theorem shiftedEdge_injOn (i j : α) (F : Family α) : Set.InjOn (shiftedEdge i j F) F := by
  apply card_image_iff.mp
  rw [← shift_as_image,shift_card]

private theorem mixed_intersection {i j : α} {F : Family α} {t : ℕ} (h : IntersectsAtLeast t F)
    {A B : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hm : moves i j F A) (hn : ¬moves i j F B) :
    t ≤ (exchange i j A ∩ B).card := by
  by_cases hj : j ∈ B
  · by_cases hi : i ∈ B
    · have hfix : exchange i j B = B := by ext x; simp only [mem_exchange,Equiv.swap_apply_def]; split_ifs <;> grind
      have hh := h A ha B hb
      rwa [← hfix,← exchange_inter,card_exchange]
    · have hB : exchange i j B ∈ F := by by_contra he; exact hn ⟨hi,hj,he⟩
      have hh := h A ha _ hB
      have he := exchange_inter i j A (exchange i j B)
      rw [exchange_twice] at he
      rwa [← he,card_exchange]
  · have sub : A ∩ B ⊆ exchange i j A ∩ B := by
      rw [exchange_eq_insert hm.1 hm.2.1]
      intro x hx
      obtain ⟨hxA,hxB⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨fun e => hj (e ▸ hxB),hxA⟩),hxB⟩
    exact (h A ha B hb).trans (card_le_card sub)

theorem shift_intersecting (i j : α) {F : Family α} {t : ℕ} (h : IntersectsAtLeast t F) :
    IntersectsAtLeast t (shift i j F) := by
  rw [shift_as_image]
  intro A hA B hB
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hA
  obtain ⟨B,hb,rfl⟩ := mem_image.mp hB
  unfold shiftedEdge
  split_ifs with hm hn hn
  · rw [← exchange_inter,card_exchange]; exact h A ha B hb
  · exact mixed_intersection h ha hb hm hn
  · rw [inter_comm]; exact mixed_intersection h hb ha hn hm
  · exact h A ha B hb

theorem shift_support {V : Finset α} {F : Family α} (hF : ∀ A ∈ F, A ⊆ V) {i j : α} (hi : i ∈ V) :
    ∀ A ∈ shift i j F, A ⊆ V := by
  intro A ha
  rw [shift_as_image] at ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
  unfold shiftedEdge
  split_ifs with h
  · rw [exchange_eq_insert h.1 h.2.1]
    exact insert_subset hi ((erase_subset ..).trans (hF _ hB))
  · exact hF _ hB

/-- A shift strictly decreases the count of any predicate lost by every moving edge. -/
private theorem count_drops {i j : α} {F : Family α} {A : Finset α} (ha : A ∈ F) (hm : moves i j F A)
    (p : Finset α → Prop) [DecidablePred p]
    (hp : ∀ B ∈ F, moves i j F B → p B ∧ ¬p (exchange i j B)) :
    ((shift i j F).filter p).card < (F.filter p).card := by
  apply card_lt_card
  have sub : (shift i j F).filter p ⊆ F.filter p := by
    intro C hC
    obtain ⟨hc,hpC⟩ := mem_filter.mp hC
    rw [shift_as_image] at hc
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
    by_cases h : moves i j F B
    · rw [shiftedEdge,ite_eq_left h] at hpC
      exact False.elim ((hp B hB h).2 hpC)
    · rw [shiftedEdge,ite_eq_right h] at hpC ⊢
      exact mem_filter.mpr ⟨hB,hpC⟩
  apply ssubset_of_subset_of_ne sub
  intro he
  have hh : A ∈ (shift i j F).filter p := by rw [he]; exact mem_filter.mpr ⟨ha,(hp A ha hm).1⟩
  obtain ⟨hA,hpA⟩ := mem_filter.mp hh
  rw [shift_as_image] at hA
  obtain ⟨B,hB,heq⟩ := mem_image.mp hA
  by_cases h : moves i j F B
  · rw [shiftedEdge,ite_eq_left h] at heq
    exact (hp B hB h).2 (heq.symm ▸ hpA)
  · rw [shiftedEdge,ite_eq_right h] at heq
    exact h (heq.symm ▸ hm)

theorem source_degree_drops {i j : α} {F : Family α} {A : Finset α} (ha : A ∈ F) (hm : moves i j F A) :
    ((shift i j F).filter (j ∈ ·)).card < (F.filter (j ∈ ·)).card :=
  count_drops ha hm _ (fun B _ h => ⟨h.2.1,by simpa using h.1⟩)

theorem target_away_drops {i j : α} {F : Family α} {A : Finset α} (ha : A ∈ F) (hm : moves i j F A) :
    (away (shift i j F) i).card < (away F i).card :=
  count_drops ha hm (i ∉ ·) (fun B _ h => ⟨h.1,by simpa using h.2.1⟩)

theorem away_le_shift {i j z : α} (F : Family α) (hne : z ≠ i) :
    (away F z).card ≤ (away (shift i j F) z).card := by
  let f := shiftedEdge i j F
  have sub : (away F z).image f ⊆ away (shift i j F) z := by
    intro B hB
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
    obtain ⟨ha,hz⟩ := mem_away.mp ha
    refine mem_away.mpr ⟨by rw [shift_as_image]; exact mem_image_of_mem _ ha,?_⟩
    by_cases h : moves i j F A
    · simp [f,shiftedEdge,h,exchange_eq_insert h.1 h.2.1,hne,hz]
    · simpa [f,shiftedEdge,h] using hz
  have hh := card_le_card sub
  rwa [card_image_of_injOn ((shiftedEdge_injOn i j F).mono (by intro A ha; exact (mem_away.mp ha).1))] at hh

end Tau4Covering
