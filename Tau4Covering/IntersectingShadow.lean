module

public import Tau4Covering.Shifts
import Mathlib.Tactic.Ring

/-! # The penultimate level in Katona's intersecting shadow theorem

For a (d−r+1)-intersecting family of d-sets the r-shadow has size at
least d/r times the family. Single-point compression permits induction on the
ground size, with a bipartite incidence count on the smallest ground. -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical FinsetFamily
variable {α : Type*} [DecidableEq α]

private theorem iterated_shadow_shift (i j : α) (F : Family α) (s : ℕ) :
    shadow^[s] (shift i j F) ⊆ shift i j (shadow^[s] F) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply (shadow_mono ih).trans
    apply UV.shadow_compression_subset_compression_shadow
    intro x hx
    obtain rfl := mem_singleton.mp hx
    exact ⟨j,mem_singleton_self _,by simp [UV.isCompressed_self]⟩

private theorem shadow_after_shift {d r : ℕ} (hr : r≤d) {F : Family α}
    (sz : (F : Set (Finset α)).Sized d) (i j : α) :
    (lowerLayer r (shift i j F)).card ≤ (lowerLayer r F).card := by
  rw [lowerLayer_eq_iterate hr (shift_size i j sz),lowerLayer_eq_iterate hr sz]
  exact (card_le_card (iterated_shadow_shift i j F (d-r))).trans_eq (shift_card ..)

private theorem push_out (V : Finset α) (x : α) {d r t : ℕ} (rd : r≤d) (F : Family α)
    (support : F ⊆ V.powersetCard d) (hi : IntersectsAtLeast t F) :
    ∃ G : Family α, G.card=F.card ∧ G ⊆ V.powersetCard d ∧ IntersectsAtLeast t G ∧
      (lowerLayer r G).card≤(lowerLayer r F).card ∧ ∀ y ∈ V, ∀ A ∈ G, ¬moves y x G A := by
  by_cases sat : ∀ y ∈ V, ∀ A ∈ F, ¬moves y x F A
  · exact ⟨F,rfl,support,hi,le_rfl,sat⟩
  · push Not at sat
    obtain ⟨y,hy,A,ha,hm⟩ := sat
    have dec := source_degree_drops ha hm
    have sz : (F : Set (Finset α)).Sized d := fun _ h => (mem_powersetCard.mp (support h)).2
    have sub := shift_support (fun E h => (mem_powersetCard.mp (support h)).1) (j := x) hy
    have new := shift_size y x sz
    obtain ⟨G,eq,sz',hi',sm,done⟩ := push_out V x rd (shift y x F)
      (fun E h => mem_powersetCard.mpr ⟨sub E h,new h⟩) (shift_intersecting y x hi)
    exact ⟨G,eq.trans (shift_card ..),sz',hi',sm.trans (shadow_after_shift rd sz y x),done⟩
termination_by (F.filter (x ∈ ·)).card

private theorem link_preserves {V : Finset α} {G : Family α} {d r : ℕ} {x : α}
    (hx : x ∈ V) (rd : r≤d) (r₀ : 0<r) (room : d+r≤V.card) (sup : G ⊆ V.powersetCard d)
    (int : IntersectsAtLeast (d-r+1) G) (sat : ∀ y ∈ V, ∀ A ∈ G, ¬moves y x G A) :
    IntersectsAtLeast (d-r+1) (link G x) := by
  intro A hA B hB
  obtain ⟨ax,a⟩ := mem_link_iff.mp hA
  obtain ⟨bx,b⟩ := mem_link_iff.mp hB
  have as := mem_powersetCard.mp (sup a); have bs := mem_powersetCard.mp (sup b)
  rw [card_insert_of_notMem ax] at as; rw [card_insert_of_notMem bx] at bs
  by_contra! h
  have old := int _ a _ b
  rw [← insert_inter_distrib,card_insert_of_notMem (fun m => ax (mem_inter.mp m).1)] at old
  have cnt := card_union_add_card_inter A B
  have supp := (split_support (x := x) sup).2
  have sub : A ∪ B ⊆ V.erase x := union_subset (mem_powersetCard.mp (supp hA)).1 (mem_powersetCard.mp (supp hB)).1
  have size : (V.erase x).card=V.card-1 := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := sdiff_nonempty_of_card_lt_card (show (A ∪ B).card < (V.erase x).card by omega)
  obtain ⟨yV,notIn⟩ := mem_sdiff.mp hy
  have cap := (mem_erase.mp yV).1
  have hyA : y ∉ A := fun m => notIn (mem_union_left _ m)
  have hyB : y ∉ B := fun m => notIn (mem_union_right _ m)
  have notA : y ∉ insert x A := by simp [cap,hyA]
  have moved : exchange y x (insert x A) ∈ G := by
    by_contra bad; exact sat _ (mem_erase.mp yV).2 _ a ⟨notA,mem_insert_self ..,bad⟩
  rw [exchange_eq_insert notA (mem_insert_self ..),erase_insert ax] at moved
  have inter := int _ moved _ b
  have e : insert y A ∩ insert x B=A ∩ B := by ext; simp only [mem_inter,mem_insert]; grind
  rw [e] at inter; omega

private theorem boundary_density {V : Finset α} {d r : ℕ} (pos : 0<r) (rd : r≤d)
    (room : V.card≤d+r-1) (F : Family α) (support : F ⊆ V.powersetCard d) :
    d*F.card≤r*(lowerLayer r F).card := by
  let w := (d-1).choose (r-1)
  have wp : 0<w := Nat.choose_pos (by omega)
  have h := layer_density V F rd support
  have b := Nat.choose_le_choose (d-r) (show V.card-r ≤ d-1 by omega)
  have sym : (d-1).choose (d-r)=w := Nat.choose_symm_of_eq_add (by omega)
  rw [sym] at b
  have m := h.trans (Nat.mul_le_mul_left _ b)
  have id := Nat.add_one_mul_choose_eq (d-1) (r-1)
  rw [show d-1+1=d by omega,show r-1+1=r by omega] at id
  change d*w=d.choose r*r at id
  apply Nat.le_of_mul_le_mul_right (c := w) _ wp
  calc d*F.card*w = F.card*(d*w) := by ring
       _ = (F.card*d.choose r)*r := by rw [id]; ring
       _ ≤ _ := Nat.mul_le_mul_right r m
       _ = _ := by ring

/-- Katona's intersection-shadow estimate at shadow level d−t+1. -/
theorem katona_penultimate (V : Finset α) {d r : ℕ} (pos : 0<r) (rd : r≤d)
    (F : Family α) (support : F ⊆ V.powersetCard d) (hi : IntersectsAtLeast (d-r+1) F) :
    d*F.card≤r*(lowerLayer r F).card := by
  by_cases bottom : V.card≤d+r-1
  · exact boundary_density pos rd bottom F support
  by_cases one : r=1
  · subst r
    obtain empty | ⟨A,hA⟩ := F.eq_empty_or_nonempty
    · simp [empty]
    · have eq : F={A} := by
        ext B; constructor
        · intro hB
          have sizeA := (mem_powersetCard.mp (support hA)).2
          have sizeB := (mem_powersetCard.mp (support hB)).2
          have atMost := hi A hA B hB
          have inc : A ∩ B=A := eq_of_subset_of_card_le inter_subset_left (by omega)
          have inc' : A ⊆ B := fun i h => (mem_inter.mp (inc ▸ h)).2
          exact mem_singleton.mpr (eq_of_subset_of_card_le inc' (by omega)).symm
        · intro h; exact mem_singleton.mp h ▸ hA
      have a := (mem_powersetCard.mp (support hA)).2
      simp [eq,lowerLayer,card_powersetCard,a]
  have v₀ : 0<V.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp v₀
  obtain ⟨G,eq,sub,int,sm,sat⟩ := push_out V x rd F support hi
  obtain ⟨out,inc⟩ := split_support (x := x) sub
  have home : IntersectsAtLeast (d-r+1) (away G x) := fun A a B b => int _ (mem_away.mp a).1 _ (mem_away.mp b).1
  have awayP := katona_penultimate (V.erase x) pos rd (away G x) out home
  have inside := link_preserves hx rd pos (by omega) sub int sat
  have same : (d-1)-(r-1)+1=d-r+1 := by omega
  have linkP := katona_penultimate (V.erase x) (by omega : 0<r-1) (by omega : r-1≤d-1)
    (link G x) inc (same ▸ inside)
  let L := (lowerLayer (r-1) (link G x)).card
  change (d-1)*(link G x).card≤(r-1)*L at linkP
  have gain : (link G x).card≤L := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (show r-1≤d-1 by omega)).trans linkP) (by omega : 0<r-1)
  have scaled := Nat.add_le_add linkP gain
  rw [← Nat.succ_mul,← Nat.succ_mul] at scaled
  change (d-1+1)*(link G x).card≤(r-1+1)*L at scaled
  rw [show d-1+1=d by omega,show r-1+1=r by omega] at scaled
  have part := layer_split (F := G) (x := x) (r-1)
  rw [show r-1+1=r by omega] at part
  have total := Nat.add_le_add awayP scaled
  rw [← Nat.mul_add,← Nat.mul_add,card_away_add_link,eq] at total
  exact total.trans (Nat.mul_le_mul_left _ (part.trans sm))
termination_by V.card
decreasing_by all_goals rw [card_erase_of_mem hx]; omega

end Tau4Covering
