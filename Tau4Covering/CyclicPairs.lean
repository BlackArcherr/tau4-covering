module

public import Tau4Covering.LocalLoss

/-! # The three-pair construction in Appendix Д.3 -/

@[expose] public section

namespace Tau4Covering.CyclicPairs
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A common part contains the two disjoint petals of the preceding pair. -/
structure Part (α : Type*) where
  pts : Finset α
  left : Finset α
  right : Finset α
  lsub : left ⊆ pts
  rsub : right ⊆ pts
  separate : Disjoint left right
  ln : left.Nonempty
  rn : right.Nonempty

def pair (X Y : Part α) : Family α := {X.pts ∪ Y.left,X.pts ∪ Y.right}
def core (X Y Z : Part α) := pair X Y ∪ pair Y Z ∪ pair Z X
def hits (D S : Finset α) := ∃ x ∈ D, x ∈ S

private theorem meets_pair (D : Finset α) (X Y : Part α) :
    Covers (pair X Y) D ↔ hits D X.pts ∨ (hits D Y.left ∧ hits D Y.right) := by
  have split (S T : Finset α) : hits D (S ∪ T) ↔ hits D S ∨ hits D T := by
    simp only [hits,mem_union,and_or_left,exists_or]
  change (∀ E ∈ ({X.pts ∪ Y.left,X.pts ∪ Y.right} : Family α), hits D E) ↔ _
  simp [split,or_and_left]

omit [DecidableEq α] in
private theorem different {S T : Finset α} (d : Disjoint S T) {x y : α} (hx : x ∈ S) (hy : y ∈ T) : x≠y :=
  fun e => disjoint_left.mp d hx (e ▸ hy)

private theorem three {D : Finset α} {x y z : α} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : 3≤D.card := by
  have sub : {x,y,z} ⊆ D := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have h := card_le_card sub; rwa [card_triple_eq_three_iff.mpr ⟨xy,xz,yz⟩] at h

private theorem two_petals {D T : Finset α} (Y : Part α) (d : Disjoint Y.pts T)
    (pair : hits D Y.left ∧ hits D Y.right) (third : hits D T) : 3≤D.card := by
  obtain ⟨⟨x,dx,hx⟩,⟨y,dy,hy⟩⟩ := pair
  obtain ⟨z,dz,hz⟩ := third
  exact three dx dy dz (different Y.separate hx hy) (different d (Y.lsub hx) hz) (different d (Y.rsub hy) hz)

private theorem core_min (X Y Z : Part α) (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts)
    (zx : Disjoint Z.pts X.pts) : CoverAtLeast (core X Y Z) 3 := by
  intro D h
  simp only [core,Config.covers_union,meets_pair] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  by_cases dx : hits D X.pts
  · by_cases dy : hits D Y.pts
    · rcases c with dz|px
      · obtain ⟨x,dx,mx⟩ := dx; obtain ⟨y,dy,my⟩ := dy; obtain ⟨z,dz,mz⟩ := dz
        exact three dx dy dz (different xy mx my) (different zx.symm mx mz) (different yz my mz)
      · exact two_petals X xy px dy
    · exact two_petals Z zx (b.resolve_left dy) dx
  · have no : ¬(hits D X.left ∧ hits D X.right) := by
      rintro ⟨⟨v,hv,m⟩,_⟩; exact dx ⟨v,hv,X.lsub m⟩
    exact two_petals Y yz (a.resolve_left dx) (c.resolve_right no)

private theorem hits_others (X Y Z : Part α) {P : Finset α} (inY : P ⊆ Y.pts) (non : P.Nonempty) :
    Covers (core X Y Z) (X.pts ∪ P) := by
  obtain ⟨x,hx⟩ := X.ln; obtain ⟨q,hq⟩ := X.rn; obtain ⟨y,hy⟩ := non
  simp only [core,Config.covers_union,meets_pair]
  exact ⟨⟨Or.inl ⟨x,mem_union_left _ (X.lsub hx),X.lsub hx⟩,
    Or.inl ⟨y,mem_union_right _ hy,inY hy⟩⟩,Or.inr ⟨⟨x,mem_union_left _ (X.lsub hx),hx⟩,
    ⟨q,mem_union_left _ (X.rsub hq),hq⟩⟩⟩

private theorem cover_rotation (X Y Z : Part α) (D : Finset α) :
    Covers (core Y Z X) D ↔ Covers (core X Y Z) D := by
  simp only [core,Config.covers_union]; tauto

private theorem pair_hits (X Y Z : Part α) {A : Finset α} (h : A ∈ pair X Y) : Covers (core X Y Z) A := by
  rcases (show A=X.pts ∪ Y.left ∨ A=X.pts ∪ Y.right by simpa [pair] using h) with rfl|rfl
  · exact hits_others X Y Z Y.lsub Y.ln
  · exact hits_others X Y Z Y.rsub Y.rn

private theorem pair_subset (X Y : Part α) {A : Finset α} (h : A ∈ pair X Y) : A ⊆ X.pts ∪ Y.pts := by
  rcases (show A=X.pts ∪ Y.left ∨ A=X.pts ∪ Y.right by simpa [pair] using h) with rfl|rfl
  · exact union_subset_union_right Y.lsub
  · exact union_subset_union_right Y.rsub

private theorem pair_card (X Y : Part α) (xy : Disjoint X.pts Y.pts) : (pair X Y).card=2 := by
  obtain ⟨y,hy⟩ := Y.ln
  have neq : X.pts ∪ Y.left ≠ X.pts ∪ Y.right := by
    intro e
    have mem := e ▸ (mem_union_right X.pts hy)
    rcases mem_union.mp mem with a|b
    · exact disjoint_left.mp xy a (Y.lsub hy)
    · exact disjoint_left.mp Y.separate hy b
  exact card_pair neq

private theorem pair_sep (X Y Z : Part α) (zx : Disjoint Z.pts X.pts) (zy : Disjoint Z.pts Y.pts) :
    Disjoint (pair X Y) (pair Y Z) := by
  apply disjoint_left.mpr
  intro E ea eb
  have sub := pair_subset X Y ea
  have hit {P : Finset α} (p : P ⊆ Z.pts) (hp : P.Nonempty) (eq : E=Y.pts ∪ P) : False := by
    obtain ⟨z,hz⟩ := hp
    have m : z ∈ E := eq ▸ mem_union_right _ hz
    rcases mem_union.mp (sub m) with h|h
    · exact disjoint_left.mp zx (p hz) h
    · exact disjoint_left.mp zy (p hz) h
  rcases (show E=Y.pts ∪ Z.left ∨ E=Y.pts ∪ Z.right by simpa [pair] using eb) with h|h
  · exact hit Z.lsub Z.ln h
  · exact hit Z.rsub Z.rn h

/-- All six edges are distinct, pairwise intersecting, and their covering number is exactly three. -/
theorem admissible (X Y Z : Part α) (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts)
    (zx : Disjoint Z.pts X.pts) :
    (core X Y Z).card=6 ∧ ((core X Y Z : Family α) : Set (Finset α)).Intersecting ∧
    CoverAtLeast (core X Y Z) 3 ∧ ∃ D, D.card=3 ∧ Covers (core X Y Z) D := by
  have a := pair_sep X Y Z zx yz.symm; have b := pair_sep Y Z X xy zx.symm
  have c := pair_sep Z X Y yz xy.symm
  have size : (core X Y Z).card=6 := by
    unfold core
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨c.symm,b⟩),card_union_of_disjoint a,
      pair_card X Y xy,pair_card Y Z yz,pair_card Z X zx]
  refine ⟨size,?_,core_min X Y Z xy yz zx,?_⟩
  · intro E hE F hF
    have cov : Covers (core X Y Z) E := by
      rcases mem_union.mp hE with h|h
      · rcases mem_union.mp h with h|h
        · exact pair_hits X Y Z h
        · exact (cover_rotation X Y Z E).mp (pair_hits Y Z X h)
      · exact (cover_rotation X Y Z E).mp ((cover_rotation Y Z X E).mp (pair_hits Z X Y h))
    exact not_disjoint_iff.mpr (cov F hF)
  · obtain ⟨x,hx⟩ := X.ln; obtain ⟨y,hy⟩ := Y.ln; obtain ⟨z,hz⟩ := Z.ln
    refine ⟨{x,y,z},card_triple_eq_three_iff.mpr ⟨different xy (X.lsub hx) (Y.lsub hy),
      different zx.symm (X.lsub hx) (Z.lsub hz),different yz (Y.lsub hy) (Z.lsub hz)⟩,?_⟩
    simp only [core,Config.covers_union,meets_pair]
    exact ⟨⟨Or.inl ⟨x,by simp,X.lsub hx⟩,Or.inl ⟨y,by simp,Y.lsub hy⟩⟩,Or.inl ⟨z,by simp,Z.lsub hz⟩⟩

end Tau4Covering.CyclicPairs
