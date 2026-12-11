module

public import Tau4Covering.Statement
public import Mathlib.Logic.Equiv.Fintype

/-! # Relabelling the FOT configuration and its completed family -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def relabel (e : α ≃ β) (F : Family α) : Family β :=
  F.image (fun A => A.map e.toEmbedding)

omit [DecidableEq α] in
@[simp] theorem mem_relabel {e : α ≃ β} {F : Family α} {A : Finset α} :
    A.map e.toEmbedding ∈ relabel e F ↔ A ∈ F := by
  simp [relabel]

omit [DecidableEq α] in
@[simp] theorem card_relabel (e : α ≃ β) (F : Family α) : (relabel e F).card = F.card :=
  card_image_of_injective _ (map_injective _)

omit [DecidableEq α] in
theorem covers_relabel (e : α ≃ β) (F : Family α) (P : Finset α) :
    Covers (relabel e F) (P.map e.toEmbedding) ↔ Covers F P := by
  constructor
  · intro h A hA
    obtain ⟨b, hb, ha⟩ := h (A.map e.toEmbedding) (mem_relabel.mpr hA)
    exact ⟨e.symm b, mem_map_equiv.mp hb, mem_map_equiv.mp ha⟩
  · intro h B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨a, ha, hab⟩ := h A hA
    exact ⟨e a, mem_map_of_mem _ ha, mem_map_of_mem _ hab⟩

omit [DecidableEq α] in
private theorem relabel_ext (e : α ≃ β) (F : Family α) (G : Family β)
    (h : ∀ A : Finset α, A ∈ F ↔ A.map e.toEmbedding ∈ G) : relabel e F = G := by
  ext B
  obtain ⟨A, rfl⟩ := (Equiv.finsetCongr e).surjective B
  exact mem_relabel.trans (h A)

omit [DecidableEq α] in
private theorem coversOf_relabel (e : α ≃ β) (V : Finset α) (r : ℕ) (F : Family α) :
    relabel e (coversOf V r F) = coversOf (V.map e.toEmbedding) r (relabel e F) := by
  apply relabel_ext
  intro A
  simp [covers_relabel]

theorem star_relabel (e : α ≃ β) (V : Finset α) (x : α) (r : ℕ) (F : Family α) :
    relabel e (star V x r F) = star (V.map e.toEmbedding) (e x) r (relabel e F) := by
  have hg := coversOf_relabel e (V.erase x) r F
  simp only [map_erase, Equiv.coe_toEmbedding] at hg
  unfold star
  rw [← hg]
  simp [relabel, image_union, image_image, Function.comp_def, map_insert]

private noncomputable def Block.word (B : Block α) : List α :=
  B.p :: B.q :: ((B.pts.erase B.p).erase B.q).toList

@[simp] private theorem Block.word_mem (B : Block α) (x : α) : x ∈ B.word ↔ x ∈ B.pts := by
  simp only [Block.word, List.mem_cons, mem_toList, mem_erase]
  have := B.hp; have := B.hq
  grind

@[simp] private theorem Block.word_nodup (B : Block α) : B.word.Nodup := by
  simp [Block.word, B.ne, nodup_toList]

@[simp] private theorem Block.word_len (B : Block α) : B.word.length = B.pts.card := by
  have hp := B.hp
  have hq : B.q ∈ B.pts.erase B.p := mem_erase.mpr ⟨B.ne.symm, B.hq⟩
  have h2 := one_lt_card.mpr ⟨_, hp, _, B.hq, B.ne⟩
  simp [Block.word, card_erase_of_mem hq, card_erase_of_mem hp]; omega

private theorem Block.word_data {B : Block α} {C : Block β} {e : α ≃ β}
    (h : B.word.map e = C.word) :
    B.pts.map e.toEmbedding = C.pts ∧ e B.p = C.p ∧ e B.q = C.q := by
  have hp := List.cons.inj h
  have hq := List.cons.inj hp.2
  refine ⟨?_, hp.1, hq.1⟩
  ext y
  rw [← C.word_mem, ← h, List.mem_map, mem_map]
  simp only [Block.word_mem, Equiv.coe_toEmbedding]

private noncomputable def Config.word {k : ℕ} (c : Config α k) : List α :=
  c.center :: (c.X.word ++ (c.Y.word ++ c.Z.word))

private theorem Config.word_nodup {k : ℕ} (c : Config α k) : c.word.Nodup := by
  simp only [Config.word, List.nodup_cons, List.mem_append, Block.word_mem, not_or,
    List.nodup_append, Block.word_nodup, true_and]
  have xy := disjoint_left.mp c.xy
  have yz := disjoint_left.mp c.yz
  have xz := disjoint_left.mp c.zx.symm
  have ⟨ox, oy, oz⟩ := c.outside
  grind [Block.word_mem]

omit [DecidableEq α] in
private theorem exists_perm_of_lists (l s : List α) (hl : l.Nodup) (hs : s.Nodup)
    (hc : l.length = s.length) : ∃ e : Equiv.Perm α, l.map e = s := by
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair l.get (s.get ∘ Fin.cast hc)
    hl.injective_get (hs.injective_get.comp (finCongr hc).injective)
  refine ⟨e, List.ext_getElem (by simp [hc]) ?_⟩
  intro i hi hj
  simpa using he ⟨i, by simpa using hi⟩

/-- All configurations of the same block size give copies of a single family. -/
theorem Config.exists_relabel {k : ℕ} [Fintype α] (c d : Config α k) :
    ∃ e : Equiv.Perm α, e c.center = d.center ∧
      relabel e c.core = d.core ∧ relabel e c.family = d.family := by
  obtain ⟨e, he⟩ := exists_perm_of_lists c.word d.word c.word_nodup d.word_nodup
    (by simp [Config.word, c.sizes.1, c.sizes.2.1, c.sizes.2.2, d.sizes.1, d.sizes.2.1, d.sizes.2.2])
  simp only [Config.word, List.map_cons, List.map_append, List.cons.injEq] at he
  obtain ⟨hx, hyz⟩ := List.append_inj he.2 (by simp [c.sizes.1, d.sizes.1])
  obtain ⟨hy, hz⟩ := List.append_inj hyz (by simp [c.sizes.2.1, d.sizes.2.1])
  obtain ⟨xp, x1, x2⟩ := Block.word_data hx
  obtain ⟨yp, y1, y2⟩ := Block.word_data hy
  obtain ⟨zp, z1, z2⟩ := Block.word_data hz
  have hcore : relabel e c.core = d.core := by
    simp [relabel, Config.core, Config.edges, map_insert, xp, yp, zp, x1, x2, y1, y2, z1, z2]
  refine ⟨e, he.1, hcore, ?_⟩
  simp [Config.family, star_relabel, he.1, hcore]

theorem IsCopy.card_eq {n : ℕ} {F G : Family (Fin n)} (h : IsCopy F G) :
    F.card = G.card := by
  obtain ⟨e, rfl⟩ := h
  exact card_relabel e G

theorem Config.isCopy {n k : ℕ} (c d : Config (Fin n) k) : IsCopy c.family d.family := by
  obtain ⟨e, _, _, h⟩ := d.exists_relabel c
  exact ⟨e, h.symm⟩

end Tau4Covering
