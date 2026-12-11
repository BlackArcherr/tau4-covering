module

public import Tau4Covering.WindowTheorem
public import Tau4Covering.Relabel

/-! # Recovering the core and its centre under ambient permutations -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem away_star (V : Finset α) (x : α) (r : ℕ) (G : Family α) (out : ∀ A ∈ G, x ∉ A) :
    away (star V x r G) x=G := by
  ext A; simp only [mem_away,star,mem_union,mem_image]
  constructor
  · rintro ⟨h,no⟩; rcases h with h | ⟨P,_,rfl⟩
    · exact h
    · exact False.elim (no (mem_insert_self ..))
  · intro h; exact ⟨Or.inl h,out A h⟩

theorem away_relabel (σ : α ≃ β) (G : Family α) (x : α) :
    away (relabel σ G) (σ x) = relabel σ (away G x) := by
  ext A
  obtain ⟨P,rfl⟩ := (Equiv.finsetCongr σ).surjective A
  change P.map σ.toEmbedding ∈ away (relabel σ G) (σ x) ↔ P.map σ.toEmbedding ∈ relabel σ (away G x)
  simp [mem_relabel]

theorem away_mono {F G : Family α} (h : F ⊆ G) (x : α) : away F x ⊆ away G x :=
  fun _ ha => mem_away.mpr ⟨h (mem_away.mp ha).1,(mem_away.mp ha).2⟩

theorem centre_of_contained_copy {n k : ℕ} (c : Config (Fin n) k) {F : Family (Fin n)}
    (h : ∃ σ : Equiv.Perm (Fin n), F ⊆ relabel σ c.family) :
    ∃ x, (away F x).card ≤ 6 := by
  obtain ⟨σ,sub⟩ := h
  refine ⟨σ c.center,?_⟩
  have hh := card_le_card (away_mono sub (σ c.center))
  rw [away_relabel,card_relabel,Config.family,away_star _ _ _ _ (fun _ => c.outside_core),c.card_core] at hh
  exact hh

/-- All members of a completed star except its core and the members avoiding
y use both x and y. -/
theorem offcentre_bound (x y : Fin n) (ne : y ≠ x) (G : Family (Fin n)) {k : ℕ} (hk : 2 ≤ k) :
    let F := star univ x (k-1) G
    F.card ≤ (away F y).card+G.card+(n-2).choose (k-2) := by
  let V := (univ : Finset (Fin n)).erase x
  let F := star univ x (k-1) G
  let T := (V.powersetCard (k-1)).filter ({y} ⊆ ·)
  have incl : F ⊆ (away F y ∪ G) ∪ T.image (insert x) := by
    intro A h
    by_cases hy : y ∈ A
    · change A ∈ G ∪ _ at h
      rcases mem_union.mp h with h | h
      · exact mem_union_left _ (mem_union_right _ h)
      · obtain ⟨P,hP,rfl⟩ := mem_image.mp h
        obtain ⟨hV,hc,_⟩ := mem_coversOf.mp hP
        have hyp := (mem_insert.mp hy).resolve_left ne
        exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hV,hc⟩,
          singleton_subset_iff.mpr hyp⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_away.mpr ⟨h,hy⟩))
  have card : T.card=(n-2).choose (k-2) := by
    have inV : {y} ⊆ V := singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,mem_univ _⟩)
    rw [show T.card=_ from card_filter_powersetCard_subset {y} V (k-1) inV (by simp; omega),
      card_singleton,show V.card=n-1 by simp [V,card_erase_of_mem],
      show n-1-1=n-2 by omega,show k-1-1=k-2 by omega]
  have h := (card_le_card incl).trans (card_union_le ..)
  have hu := card_union_le (away F y) G
  have hT := card_image_le (s := T) (f := insert x)
  change F.card ≤ (away F y).card+G.card+(n-2).choose (k-2); omega

theorem unique_window_centre {k s n : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    (x : Fin n) (G : Family (Fin n)) (hg : G.card=6) (sub : ∀ A ∈ G, A ⊆ univ.erase x)
    (sz : (G : Set (Finset (Fin n))).Sized k) (hi : (G : Set (Finset (Fin n))).Intersecting)
    (ht : CoverAtLeast G 3) (y : Fin n) (ne : y ≠ x) :
    6 < (away (star univ x (k-1) G) y).card := by
  have h := offcentre_bound x y ne G (by omega : 2 ≤ k)
  dsimp only at h; rw [hg] at h
  have count := (six_completion_card hk hn (H := star univ x (k-1) G)
    ⟨x,G,hg,sub,sz,hi,ht,rfl⟩).2.2.2
  have top := window_top_gap hk
  rw [show 2*k+s-1=n-2 by omega] at top
  have pos := Nat.choose_pos (by omega : k-1 ≤ k+s)
  have big : 13 ≤ (2*k+1+s)*(k+s)*20 := by
    have := Nat.mul_pos (by omega : 0<2*k+1+s) (by omega : 0<k+s); omega
  have price := (Nat.mul_le_mul_right ((k+s).choose (k-1)) big).trans_lt top
  have pas := Nat.choose_succ_succ' (n-2) (k-2)
  rw [show n-2+1=n-1 by omega,show k-2+1=k-1 by omega] at pas
  omega

end Tau4Covering
