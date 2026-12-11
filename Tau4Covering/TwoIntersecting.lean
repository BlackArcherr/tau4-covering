module

public import Tau4Covering.Shifts

/-! # A cardinal bound for 2-intersecting uniform families -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Saturate shifts out of one distinguished point. Each effective shift
strictly decreases its degree, so no ordering of the other points is needed. -/
private theorem saturate_out {t : ℕ} (V : Finset α) (x : α) (F : Family α) {k : ℕ}
    (hi : IntersectsAtLeast t F) (hs : (F : Set (Finset α)).Sized k) (hV : ∀ A ∈ F, A ⊆ V) :
    ∃ G : Family α, G.card=F.card ∧ IntersectsAtLeast t G ∧ (G : Set (Finset α)).Sized k ∧
      (∀ A ∈ G, A ⊆ V) ∧ ∀ y ∈ V, ∀ A ∈ G, ¬ moves y x G A := by
  by_cases done : ∀ y ∈ V, ∀ A ∈ F, ¬ moves y x F A
  · exact ⟨F,rfl,hi,hs,hV,done⟩
  · push Not at done
    obtain ⟨y,hy,A,ha,hm⟩ := done
    have decrease := source_degree_drops ha hm
    obtain ⟨G,hc,hI,hS,hsub,hfinish⟩ := saturate_out V x (shift y x F) (shift_intersecting y x hi)
      (shift_size y x hs) (shift_support hV hy)
    exact ⟨G,hc.trans (shift_card ..),hI,hS,hsub,hfinish⟩
termination_by (F.filter (x ∈ ·)).card

private theorem saturated_link {t : ℕ} {V : Finset α} {x : α} {F : Family α} {k : ℕ} (_hk : t ≤ k)
    (hroom : 2*k-t < V.card) (hi : IntersectsAtLeast t F) (hs : (F : Set (Finset α)).Sized k)
    (sat : ∀ y ∈ V, ∀ A ∈ F, ¬moves y x F A) :
    IntersectsAtLeast t (link F x) := by
  intro A hA B hB
  obtain ⟨hnA,ha⟩ := mem_link_iff.mp hA
  obtain ⟨hnB,hb⟩ := mem_link_iff.mp hB
  by_contra! hsmall
  have he : insert x A ∩ insert x B = insert x (A ∩ B) := by ext; simp; tauto
  have hnon : x ∉ A ∩ B := fun h => hnA (mem_inter.mp h).1
  have h₂ := hi _ ha _ hb
  rw [he,card_insert_of_notMem hnon] at h₂
  have hcard := card_union_add_card_inter (insert x A) (insert x B)
  rw [he,card_insert_of_notMem hnon,hs ha,hs hb] at hcard
  obtain ⟨y,hy⟩ := sdiff_nonempty_of_card_lt_card
    (by omega : (insert x A ∪ insert x B).card < V.card)
  obtain ⟨hyV,hout⟩ := mem_sdiff.mp hy
  have hny : y ∉ insert x A := fun h => hout (mem_union_left _ h)
  have hnB' : y ∉ insert x B := fun h => hout (mem_union_right _ h)
  have hh : exchange y x (insert x A) ∈ F := by
    by_contra hf; exact sat y hyV _ ha ⟨hny,mem_insert_self ..,hf⟩
  have h1 := hi _ hh _ hb
  rw [show exchange y x (insert x A) = insert y A by rw [exchange_eq_insert hny (mem_insert_self ..),erase_insert hnA]] at h1
  have h' : insert y A ∩ insert x B = A ∩ B := by ext; simp only [mem_inter,mem_insert]; grind
  rw [h'] at h1; omega

/-- A 2-intersecting k-uniform family has at most (n choose k-t) members.
In the tight-ground case this is binomial symmetry; otherwise a saturated
last point preserves two-intersection in both sections. -/
theorem intersecting_rank_bound {t : ℕ} (ht : 1 ≤ t) (V : Finset α) (F : Family α) {k : ℕ} (hk : t ≤ k)
    (hn : 2*k-t ≤ V.card) (hs : (F : Set (Finset α)).Sized k)
    (hV : ∀ A ∈ F, A ⊆ V) (hi : IntersectsAtLeast t F) : F.card ≤ V.card.choose (k-t) := by
  induction V using Finset.strongInductionOn generalizing k F with
  | _ V ih =>
    by_cases eq : 2*k-t=V.card
    · have hsub : F ⊆ V.powersetCard k := fun A h => mem_powersetCard.mpr ⟨hV A h,hs h⟩
      have hh := card_le_card hsub
      rwa [card_powersetCard,Nat.choose_symm_of_eq_add (n := V.card) (a := k) (b := k-t) (by omega)] at hh
    by_cases hk₂ : k=t
    · subst k
      have h := Finset.card_le_one.mpr (fun A ha B hb => by
        have hI := hi A ha B hb
        have hA := hs ha
        have hB := hs hb
        have he := eq_of_subset_of_card_le (inter_subset_left (s₁ := A) (s₂ := B)) (by omega)
        have he' := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := B)) (by omega)
        exact he.symm.trans he')
      simpa using h
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < V.card)
    obtain ⟨G,hGc,hG,hGs,hGV,sat⟩ := saturate_out V x F hi hs hV
    have sub : G ⊆ V.powersetCard k := fun A ha => mem_powersetCard.mpr ⟨hGV A ha,hGs ha⟩
    obtain ⟨ha,hl⟩ := split_support (x := x) sub
    have hv := card_erase_of_mem hx
    have h₁ := ih (V.erase x) (erase_ssubset hx) (away G x) hk (by omega)
      (fun A h => (mem_powersetCard.mp (ha h)).2) (fun A h => (mem_powersetCard.mp (ha h)).1)
      (fun A hA B hB => hG _ (mem_away.mp hA).1 _ (mem_away.mp hB).1)
    have h₂ := ih (V.erase x) (erase_ssubset hx) (link G x) (by omega : t ≤ k-1) (by omega)
      (fun A h => (mem_powersetCard.mp (hl h)).2) (fun A h => (mem_powersetCard.mp (hl h)).1)
      (saturated_link hk (by omega) hG hGs sat)
    have hpas := Nat.choose_succ_succ' (V.erase x).card (k-1-t)
    rw [show (V.erase x).card+1 = V.card by omega,show k-1-t+1=k-t by omega] at hpas
    have hh := card_away_add_link G x
    omega

theorem two_intersecting_card (V : Finset α) (F : Family α) {k : ℕ} (hk : 2 ≤ k)
    (hn : 2*k-2 ≤ V.card) (hs : (F : Set (Finset α)).Sized k)
    (hV : ∀ A ∈ F, A ⊆ V) (hi : IntersectsAtLeast 2 F) : F.card ≤ V.card.choose (k-2) :=
  intersecting_rank_bound (by decide : 1 ≤ 2) V F hk hn hs hV hi

end Tau4Covering
