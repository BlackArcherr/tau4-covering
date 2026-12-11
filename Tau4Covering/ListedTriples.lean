module

public import Tau4Covering.ClusterTriples

/-! # Exact losses of a star, a triangle and a path in the linear range -/

@[expose] public section
namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- A is the middle edge. The overlap of the two outer avoidance layers
cancels the threefold overlap unless the triple has a common (k-1)-set. -/
theorem listed_triple_loss {V A B C : Finset α} {k r : ℕ}
    (sa : A ⊆ V) (sb : B ⊆ V) (sc : C ⊆ V)
    (a : A.card=k) (b : B.card=k) (c : C.card=k)
    (ab : distance A B=1) (ac : distance A C=1) (ne : B≠C) :
    let v := V.card-k
    let L := (misses V r {A,B,C}).card
    if (A ∩ B ∩ C).card+1=k then
      L+3*(v-1).choose r=3*v.choose r+(v-2).choose r
    else L+2*(v-1).choose r=3*v.choose r := by
  let D := fun P : Finset α => (V \ P).powersetCard r
  have loss : misses V r {A,B,C}=D A ∪ D B ∪ D C := by simp [D,misses_eq_biUnion,union_assoc]
  have e := card_triple_union (D A) (D B) (D C)
  have both {X Y : Finset α} (sx : X ⊆ V) (sy : Y ⊆ V) (hx : X.card=k) :
      (D X ∩ D Y).card=(V.card-k-distance X Y).choose r := by
    rw [show (D X ∩ D Y).card=_ from avoiding_pair_card _ sx sy,hx]; rfl
  have all : (D A ∩ D B ∩ D C).card=(V.card-(A ∪ B ∪ C).card).choose r := by
    unfold D
    rw [avoiding_inter,avoiding_inter,card_powersetCard,card_sdiff_of_subset (union_subset (union_subset sa sb) sc)]
  rw [← loss,both sa sb a,both sa sc a,both sb sc b,ab,ac,all] at e
  simp only [D,card_powersetCard,card_sdiff_of_subset sa,card_sdiff_of_subset sb,card_sdiff_of_subset sc,a,b,c] at e
  have cnt := card_triple_union A B C
  have ab' := card_sdiff_add_card_inter B A
  have ac' := card_sdiff_add_card_inter C A
  have bc' := card_sdiff_add_card_inter C B
  rw [inter_comm B A] at ab'
  rw [inter_comm C A] at ac'
  rw [inter_comm C B] at bc'
  have low := distance_pos (b.trans c.symm) ne
  have sub := card_le_card (show A ∩ B ∩ C ⊆ B ∩ C by grind)
  have cap := card_le_card (show A ∩ B ∩ C ⊆ A ∩ B by grind)
  have inc := card_le_card (show B ∪ C ⊆ A ∪ B ∪ C by grind)
  have union := card_sdiff_add_card C B
  rw [union_comm C B] at union
  unfold distance at ab ac low e
  dsimp only
  split
  · rw [show (A ∪ B ∪ C).card=k+2 by omega,show (C \ B).card=1 by omega,← Nat.sub_sub] at e
    omega
  · rw [show (A ∪ B ∪ C).card=k+(C \ B).card by omega,← Nat.sub_sub] at e
    omega

end Tau4Covering
