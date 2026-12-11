module

public import Tau4Covering.IntersectingShadow
public import Tau4Covering.DiversitySharp
import Mathlib.Tactic.Ring

/-! # The full integer diversity theorem quoted in Appendix А

For small diversities the comparison is a colex shadow bound. A saturated
large section is two-intersecting; its family of complements satisfies
Katona's penultimate-shadow estimate. This gives the entire range n>2k. -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private theorem sharp_representative {n k t : ℕ} (hk : 2≤k) (hn : 2*k≤n)
    (tcap : t≤(n-4).choose (k-2)) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (div : ∀ x,t≤(away F x).card) (i : Fin n) :
    ∃ G : Family (Fin n), ∃ x, G.card=F.card ∧ (G : Set (Finset (Fin n))).Sized k ∧
      (G : Set (Finset (Fin n))).Intersecting ∧ t≤(away G x).card ∧
      ((away G x).card≤(n-3).choose (k-2)+(n-4).choose (k-2) ∨ IntersectsAtLeast 2 (away G x)) := by
  by_cases sat : ∀ j, ∀ A ∈ F, ¬moves i j F A
  · exact ⟨F,i,rfl,sz,hi,div _,Or.inr (incoming_stable_two i F hi sat)⟩
  · push Not at sat
    obtain ⟨j,A,ha,hm⟩ := sat
    by_cases keep : ∀ x,t≤(away (shift i j F) x).card
    · have decrease := target_away_drops ha hm
      obtain ⟨G,x,card,rank,intG,lower,either⟩ := sharp_representative hk hn tcap (shift i j F)
        (shift_size i j sz) (intersects_one.mp (shift_intersecting i j (intersects_one.mpr hi))) keep i
      exact ⟨G,x,card.trans (shift_card ..),rank,intG,lower,either⟩
    · have ne : i≠j := fun e => hm.1 (e ▸ hm.2.1)
      obtain ⟨x,up⟩ := shift_jump_precise hk hn i j ne F sz hi div keep
      exact ⟨F,x,rfl,sz,hi,div x,Or.inl (by omega)⟩
termination_by (away F i).card

private theorem endpoint_surplus {d r a : ℕ} (rp : 0<r) (rd : r≤d) (lo : d≤a) (high : a≤d+r-1) :
    a.choose r+(d+r-1).choose d ≤ (d+r-1).choose r+a.choose d := by
  let S := range a; let V := range (d+r-1)
  have incl : S ⊆ V := range_mono high
  have m := shadow_surplus rp rd S V (V.powersetCard d) incl (by simpa [S] using lo)
    (by simp [V]; omega) (powersetCard_mono incl) (Subset.rfl)
  rw [full_lower_layer rd (by simp [V]; omega),card_powersetCard,card_powersetCard] at m
  simpa only [S,V,card_range] using m

private theorem to_large_surplus {d r a m s : ℕ} (rp : 0<r) (rd : r≤d) (lo : d≤a) (high : a≤d+r-1)
    (many : (d+r-1).choose d≤m) (kat : d*m≤r*s) : a.choose r+m≤s+a.choose d := by
  let b := d+r-1
  let w := b.choose d; let v := b.choose r
  have eq : r*v=d*w := by
    have e := Nat.choose_succ_right_eq b (r-1)
    rw [show r-1+1=r by omega,show b-(r-1)=d by dsimp [b]; omega] at e
    have sym : b.choose (r-1)=w := Nat.choose_symm_of_eq_add (by dsimp [b]; omega)
    rw [sym] at e; change r*v=d*w; simpa only [Nat.mul_comm] using e
  have cmp := endpoint_surplus rp rd lo high
  change a.choose r+w≤v+a.choose d at cmp; change w≤m at many
  have scaled := Nat.mul_le_mul_left r cmp
  rw [Nat.mul_add,Nat.mul_add,eq] at scaled
  have pay := Nat.mul_le_mul_left (d-r) many
  have wPrice : (d-r)*w=d*w-r*w := Nat.sub_mul ..
  have mPrice : (d-r)*m=d*m-r*m := Nat.sub_mul ..
  have dw := Nat.mul_le_mul_right w rd; have dm := Nat.mul_le_mul_right m rd
  apply Nat.le_of_mul_le_mul_left (c := r) _ rp
  rw [Nat.mul_add,Nat.mul_add]; omega

/-- An arbitrary integral diversity threshold in the full n>2k range. -/
theorem integral_diversity {n k a : ℕ} (hk : 3≤k) (hn : 2*k<n) (lo : n-1-k≤a) (high : a≤n-4)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (div : ∀ x, a.choose (n-1-k)≤(away F x).card) :
    F.card+a.choose (k-1) ≤ (n-1).choose (k-1)+a.choose (n-1-k) := by
  let d := n-1-k; let r := k-1
  have rd : r≤d := by dsimp [r,d]; omega
  have rp : 2≤r := by dsimp [r]; omega
  have sym : (n-4).choose d=(n-4).choose (k-3) := Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have inc := Nat.choose_le_succ_of_lt_half_left (r := k-3) (n := n-4) (by omega)
  rw [show k-3+1=k-2 by omega] at inc
  have tcap := (Nat.choose_le_choose d high).trans (sym.le.trans inc)
  obtain ⟨G,x,card,rank,int,lower,either⟩ := sharp_representative (by omega) (by omega) tcap F sz hi div ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  let H := away G x
  let L := H.image (V \ ·)
  have v : V.card=n-1 := by simp [V,card_erase_of_mem]
  have sub (A) (h : A ∈ H) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩
  have hs (A) (h : A ∈ H) : A.card=k := rank (mem_away.mp h).1
  have support : L ⊆ V.powersetCard d := by
    intro E hE; obtain ⟨A,hA,rfl⟩ := mem_image.mp hE
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset (sub A hA),v,hs A hA]⟩
  have lc : L.card=H.card := complements_size V H sub
  have w₁ : (d+r-1).choose d=(n-3).choose (k-2) := by
    rw [show d+r-1=n-3 by dsimp [d,r]; omega]; exact Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have w₂ : (d+r-2).choose (d-1)=(n-4).choose (k-2) := by
    rw [show d+r-2=n-4 by dsimp [d,r]; omega]; exact Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have bound : a.choose r+L.card ≤ (lowerLayer r L).card+a.choose d := by
    by_cases small : L.card ≤ (d+r-1).choose d+(d+r-2).choose (d-1)
    · exact two_layer_surplus rp rd lo (by dsimp [d,r]; omega) (by dsimp [d,r]; omega) L
        (fun _ h => (mem_powersetCard.mp (support h)).2) (lc ▸ lower) small
    · have inter : IntersectsAtLeast 2 H := either.resolve_left (by
        intro e; apply small; rwa [w₁,w₂,lc])
      have large : IntersectsAtLeast (d-r+1) L := by
        intro A ha B hb; obtain ⟨C,hC,rfl⟩ := mem_image.mp ha; obtain ⟨E,hE,rfl⟩ := mem_image.mp hb
        have eq : (V \ C) ∩ (V \ E)=V \ (C ∪ E) := by ext; simp; tauto
        rw [eq,card_sdiff_of_subset (union_subset (sub _ hC) (sub _ hE)),v]
        have total := card_union_add_card_inter C E; rw [hs _ hC,hs _ hE] at total
        have it := inter _ hC _ hE; dsimp [d,r]; omega
      exact to_large_surplus (by omega) rd lo (by dsimp [d,r]; omega) (by omega)
        (katona_penultimate V (by omega) rd L support large)
  rw [lc,← misses_eq_lowerLayer V r H] at bound
  have comp := card_le_card (subset_star_away (x := x) (V := univ) (r := r) (fun _ _ => subset_univ _)
    (by rwa [show r+1=k by dsimp [r]; omega]) int)
  rw [card_star _ _ _ _ (fun A h => (mem_away.mp h).2),card] at comp
  change F.card≤H.card+(coversOf V r H).card at comp
  have total := covers_add_misses V r H; rw [v] at total
  change F.card+a.choose r ≤ (n-1).choose r+a.choose d; omega

/-- The quoted integer form, with 3 ≤ u ≤ k and no restriction beyond n>2k. -/
theorem frankl_kupavskii_zakharov {n k u : ℕ} (hn : 2*k<n) (hu : 3≤u) (uk : u≤k)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (div : ∀ x, (n-u-1).choose (k-u) ≤ (away F x).card) :
    F.card+(n-u-1).choose (k-1) ≤ (n-1).choose (k-1)+(n-u-1).choose (k-u) := by
  have e : (n-u-1).choose (n-1-k)=(n-u-1).choose (k-u) := Nat.choose_symm_of_eq_add (by omega)
  have m := integral_diversity (a := n-u-1) (by omega) hn (by omega) (by omega) F sz hi (fun x => e ▸ div x)
  rwa [e] at m

end Tau4Covering
