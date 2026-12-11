module

public import Tau4Covering.BoxCount
public import Tau4Covering.Construction

/-! # Exact transversal count of the reference core (Lemma 4.1) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- r-sets in W which contain I and meet Z. -/
def requiredHit (W I Z : Finset α) (r : ℕ) : Family α :=
  ((W.powersetCard r).filter (I ⊆ ·)) \ (((W \ Z).powersetCard r).filter (I ⊆ ·))

@[simp] theorem mem_requiredHit {W I Z D : Finset α} {r : ℕ} :
    D ∈ requiredHit W I Z r ↔ D ⊆ W ∧ D.card = r ∧ I ⊆ D ∧ ∃ z ∈ D, z ∈ Z := by
  simp only [requiredHit,mem_sdiff,mem_filter,mem_powersetCard,subset_iff,mem_sdiff]
  grind

theorem card_requiredHit (W I Z : Finset α) (r : ℕ) (hI : I ⊆ W \ Z)
    (hZ : Z ⊆ W) (hr : I.card ≤ r) :
    (requiredHit W I Z r).card =
      (W.card-I.card).choose (r-I.card) - (W.card-Z.card-I.card).choose (r-I.card) := by
  have hs : ((W \ Z).powersetCard r).filter (I ⊆ ·) ⊆ (W.powersetCard r).filter (I ⊆ ·) := by
    intro D hD
    obtain ⟨hw,hh⟩ := mem_filter.mp hD
    obtain ⟨hd,hc⟩ := mem_powersetCard.mp hw
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hd.trans sdiff_subset,hc⟩,hh⟩
  rw [requiredHit,card_sdiff_of_subset hs,card_filter_powersetCard_subset _ _ _ (hI.trans sdiff_subset) hr,
    card_filter_powersetCard_subset _ _ _ hI hr,card_sdiff_of_subset hZ]

private def tailFamily (V : Finset α) (r : ℕ) (X Y Z : Block α) : Family α :=
  requiredHit (V \ X.pts) {Y.p,Y.q} Z.pts r

private theorem mem_tailFamily {V D : Finset α} {r : ℕ} (X Y Z : Block α) :
    D ∈ tailFamily V r X Y Z ↔
      D ⊆ V ∧ D.card=r ∧ (¬ ∃ x ∈ D, x ∈ X.pts) ∧ Y.p ∈ D ∧ Y.q ∈ D ∧ ∃ z ∈ D, z ∈ Z.pts := by
  simp only [tailFamily,mem_requiredHit,subset_iff,mem_insert,mem_singleton,mem_sdiff]
  grind

private theorem tail_card {V : Finset α} {k : ℕ} (hk : 3 ≤ k) (X Y Z : Block α)
    (hx : X.pts ⊆ V) (hy : Y.pts ⊆ V) (hz : Z.pts ⊆ V)
    (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts)
    (sx : X.pts.card=k-1) (sz : Z.pts.card=k-1) :
    (tailFamily V (k-1) X Y Z).card =
      (V.card-k-1).choose (k-3) - (V.card-2*k).choose (k-3) := by
  have Zsub : Z.pts ⊆ V \ X.pts := fun z h => mem_sdiff.mpr ⟨hz h,disjoint_left.mp zx h⟩
  have inn {y : α} (h : y ∈ Y.pts) : y ∈ (V \ X.pts) \ Z.pts :=
    mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hy h,disjoint_left.mp xy.symm h⟩,disjoint_left.mp yz h⟩
  have hh : {Y.p,Y.q} ⊆ (V \ X.pts) \ Z.pts := insert_subset (inn Y.hp) (singleton_subset_iff.mpr (inn Y.hq))
  unfold tailFamily
  rw [card_requiredHit _ _ _ _ hh Zsub (by rw [card_pair Y.ne]; omega),card_sdiff_of_subset hx,card_pair Y.ne,sx,sz]
  rw [show V.card-(k-1)-2 = V.card-k-1 by omega,show k-1-2=k-3 by omega,
    show V.card-(k-1)-(k-1)-2=V.card-2*k by omega]

/-- Lemma 4.1. A transversal either meets all bases, or misses exactly one.
In the latter case its two cyclic marks are forced. -/
theorem Config.transversal_count {V : Finset α} {k : ℕ} (c : Config α k) (hk : 3 ≤ k)
    (hx : c.X.pts ⊆ V) (hy : c.Y.pts ⊆ V) (hz : c.Z.pts ⊆ V) :
    (coversOf V (k-1) c.core).card = boxCount V.card (k-1) [k-1,k-1,k-1] +
      3*((V.card-k-1).choose (k-3) - (V.card-2*k).choose (k-3)) := by
  let full := coversOf V (k-1) ({c.X.pts,c.Y.pts,c.Z.pts} : Family α)
  let a := tailFamily V (k-1) c.X c.Y c.Z
  let b := tailFamily V (k-1) c.Y c.Z c.X
  let d := tailFamily V (k-1) c.Z c.X c.Y
  have parts (P : Finset α) : P ∈ full ↔ P ⊆ V ∧ P.card=k-1 ∧
      (∃ x ∈ P, x ∈ c.X.pts) ∧ (∃ x ∈ P, x ∈ c.Y.pts) ∧ ∃ x ∈ P, x ∈ c.Z.pts := by
    simp [full,Covers]
  have px := c.X.hp; have py := c.Y.hp; have pz := c.Z.hp
  have eq : coversOf V (k-1) c.core = full ∪ a ∪ b ∪ d := by
    ext P
    simp only [mem_union,parts,a,b,d,mem_tailFamily,mem_coversOf,Config.core,Config.covers_union,Config.covers_edges]
    by_cases hX : ∃ x ∈ P, x ∈ c.X.pts <;>
      by_cases hY : ∃ x ∈ P, x ∈ c.Y.pts <;>
      by_cases hZ : ∃ x ∈ P, x ∈ c.Z.pts <;>
      simp only [hX,hY,hZ,true_or,false_or,and_true,and_false,true_and,false_and,not_true_eq_false,
        not_false_eq_true,or_false] <;> grind
  have disjoint (P : Finset α) : (P ∈ full → P ∉ a ∧ P ∉ b ∧ P ∉ d) ∧
      (P ∈ a → P ∉ b ∧ P ∉ d) ∧ (P ∈ b → P ∉ d) := by
    simp only [parts,a,b,d,mem_tailFamily]
    grind
  have da : Disjoint full a := disjoint_left.mpr fun {P} hf => ((disjoint P).1 hf).1
  have db : Disjoint (full ∪ a) b := by
    apply disjoint_left.mpr; intro P hf
    rcases mem_union.mp hf with h | h
    · exact ((disjoint P).1 h).2.1
    · exact ((disjoint P).2.1 h).1
  have dd : Disjoint (full ∪ a ∪ b) d := by
    apply disjoint_left.mpr; intro P hf
    rcases mem_union.mp hf with h | h
    · rcases mem_union.mp h with h | h
      · exact ((disjoint P).1 h).2.2
      · exact ((disjoint P).2.1 h).2
    · exact (disjoint P).2.2 h
  have cf := card_disjoint_blocks V [c.X.pts,c.Y.pts,c.Z.pts] (k-1)
    (by simpa using And.intro hx (And.intro hy hz)) (by simp [c.xy,c.zx.symm,c.yz])
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil,
    c.sizes.1,c.sizes.2.1,c.sizes.2.2] at cf
  change full.card = _ at cf
  have ca := tail_card hk c.X c.Y c.Z hx hy hz c.xy c.yz c.zx c.sizes.1 c.sizes.2.2
  have cb := tail_card hk c.Y c.Z c.X hy hz hx c.yz c.zx c.xy c.sizes.2.1 c.sizes.1
  have cd := tail_card hk c.Z c.X c.Y hz hx hy c.zx c.xy c.yz c.sizes.2.2 c.sizes.2.1
  rw [eq,card_union_of_disjoint dd,card_union_of_disjoint db,card_union_of_disjoint da,cf]
  change _ + (tailFamily _ _ _ _ _).card + (tailFamily _ _ _ _ _).card + (tailFamily _ _ _ _ _).card = _
  rw [ca,cb,cd]; omega

end Tau4Covering
