module

public import Tau4Covering.Diversity
public import Tau4Covering.IntersectionSections

/-! # The integral diversity inequality for the manuscript's parameter range -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private theorem representative {n k t : ℕ} (hk : 7 ≤ k) (hn : 3*k-2 ≤ n) (tcap : t ≤ (n-4).choose (k-2))
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (div : ∀ x, t ≤ (away F x).card) (i : Fin n) :
    ∃ G : Family (Fin n), ∃ x, G.card=F.card ∧ (G : Set (Finset (Fin n))).Sized k ∧
      (G : Set (Finset (Fin n))).Intersecting ∧ t ≤ (away G x).card ∧
      (away G x).card ≤ (n-3).choose (k-2)+(n-4).choose (k-2) := by
  by_cases stable : ∀ j, ∀ A ∈ F, ¬moves i j F A
  · let V := (univ : Finset (Fin n)).erase i
    have v : V.card=n-1 := by simp [V,card_erase_of_mem]
    have bound := two_section_cap V (away F i) hk (by omega) (fun A h => mem_powersetCard.mpr
      ⟨subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩,hs (mem_away.mp h).1⟩) (incoming_stable_two i F hi stable)
    rw [v,show n-1-2=n-3 by omega,show n-1-3=n-4 by omega] at bound
    exact ⟨F,i,rfl,hs,hi,div i,bound⟩
  · push Not at stable
    obtain ⟨j,A,ha,hm⟩ := stable
    by_cases keep : ∀ x, t ≤ (away (shift i j F) x).card
    · have dec := target_away_drops ha hm
      obtain ⟨G,x,eq,sz,inter,lo,up⟩ := representative hk hn tcap (shift i j F) (shift_size i j hs)
        (intersects_one.mp (shift_intersecting i j (intersects_one.mpr hi))) keep i
      exact ⟨G,x,eq.trans (shift_card ..),sz,inter,lo,up⟩
    · have ne : i≠j := fun e => hm.1 (e ▸ hm.2.1)
      obtain ⟨x,up⟩ := shift_jump_precise (by omega) (by omega) i j ne F hs hi div keep
      exact ⟨F,x,rfl,hs,hi,div _,by omega⟩
termination_by (away F i).card

/-- The integral Frankl–Kupavskii–Zakharov bound for n≥3k−2. -/
theorem diversity_sharp {n k a : ℕ} (hk : 7 ≤ k) (hn : 3*k-2 ≤ n)
    (low : n-1-k ≤ a) (high : a ≤ n-4) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (div : ∀ x, a.choose (n-1-k) ≤ (away F x).card) :
    F.card+a.choose (k-1) ≤ (n-1).choose (k-1)+a.choose (n-1-k) := by
  let d := n-1-k
  let r := k-1
  have sym : (n-4).choose d=(n-4).choose (k-3) := Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have inc := Nat.choose_le_succ_of_lt_half_left (r := k-3) (n := n-4) (by omega)
  rw [show k-3+1=k-2 by omega] at inc
  have cap := (Nat.choose_le_choose d high).trans (sym.le.trans inc)
  obtain ⟨G,x,card,gsize,inter,thresh,small⟩ := representative hk hn cap F sz hi div ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  let H := away G x
  let L := H.image (V \ ·)
  have v : V.card=n-1 := by simp [V,card_erase_of_mem]
  have sub (A) (h : A ∈ H) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩
  have ls : (L : Set (Finset (Fin n))).Sized d := by
    intro E hE; obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
    rw [card_sdiff_of_subset (sub A hA),v,gsize (mem_away.mp hA).1]
  have lc : L.card=H.card := complements_size V H sub
  have w₁ : (d+r-1).choose d=(n-3).choose (k-2) := by
    rw [show d+r-1=n-3 by dsimp [d,r]; omega]; exact Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have w₂ : (d+r-2).choose (d-1)=(n-4).choose (k-2) := by
    rw [show d+r-2=n-4 by dsimp [d,r]; omega]; exact Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have sh := two_layer_surplus (n := n) (d := d) (r := r) (a := a) (by dsimp [r]; omega) (by dsimp [d,r]; omega)
    low (by dsimp [d,r]; omega) (by dsimp [d,r]; omega) L ls (by rw [lc]; exact thresh) (by rw [w₁,w₂,lc]; exact small)
  rw [lc,← misses_eq_lowerLayer V r H] at sh
  have upper := card_le_card (subset_star_away (x := x) (V := univ) (r := r) (fun _ _ => subset_univ _)
    (by rwa [show r+1=k by dsimp [r]; omega]) inter)
  rw [card_star _ _ _ _ (fun A h => (mem_away.mp h).2),card] at upper
  change F.card ≤ H.card+(coversOf V r H).card at upper
  have total := covers_add_misses V r H; rw [v] at total
  change F.card+a.choose r ≤ (n-1).choose r+a.choose d; omega

/-- Theorem A′, with Λ and |C₄| cancelled on opposite sides. All terms are
nonnegative integers and the formula remains valid when R_s is negative. -/
theorem diversity_aprime {n k s : ℕ} (hk : 7 ≤ k) (hn : 3*k-2 ≤ n) (hs : s ≤ k-3)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (div : ∀ x, (n-k+s-1).choose s ≤ (away F x).card) :
    F.card+(n-k+s-1).choose (k-1) ≤ (n-1).choose (k-1)+(n-k+s-1).choose s := by
  have sym : (n-k+s-1).choose (n-1-k)=(n-k+s-1).choose s := Nat.choose_symm_of_eq_add (by omega)
  have h := diversity_sharp (a := n-k+s-1) hk hn (by omega) (by omega) F sz hi (fun x => sym ▸ div x)
  rwa [sym] at h

end Tau4Covering
