module

public import Tau4Covering.SmallGround
public import Tau4Covering.ExampleCounts

/-! # The finite rank-four cases at the end of Appendix Д.3 -/

@[expose] public section

namespace Tau4Covering
open Finset

def FourAdmissible (n : ℕ) (F : Family (Fin n)) :=
  (F : Set (Finset (Fin n))).Sized 4 ∧ (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4

theorem seven_four_exact : ∃ F : Family (Fin 7), FourAdmissible 7 F ∧ F.card=35 ∧
    ∀ G, FourAdmissible 7 G → G.card≤35 := by
  obtain ⟨sz,i,t,s,max⟩ := small_ground_full (k := 4) (n := 7) (by decide) (by decide)
  refine ⟨_,⟨sz,i,t⟩,s.trans (by decide),fun G h => ?_⟩
  exact (card_le_card (max G h.1).1).trans_eq (s.trans (by decide))

theorem eight_four_exact : ∃ F : Family (Fin 8), FourAdmissible 8 F ∧ F.card=35 ∧
    ∀ G, FourAdmissible 8 G → G.card≤35 := by
  obtain ⟨S,F,_,_,sz,i,t,s,max⟩ := half_ground_maximum (k := 4) (n := 8) (by decide) (by decide)
  exact ⟨F,⟨sz,i,t⟩,s.trans (by decide),fun G h => (max G h.1 h.2.1).trans_eq (s.trans (by decide))⟩

def nineFamily : Family (Fin 9) :=
  let S : Finset (Fin 9) := {0,1,2,3,4}
  insert (univ \ S) ((univ.powersetCard 4).filter (fun A => (A ∩ S).card=3))

/-- The 41-edge family is attained by choosing three of five marked points
and one outside, together with the four outside points as the last edge. -/
theorem nine_four_attained : FourAdmissible 9 nineFamily ∧ nineFamily.card=41 := by
  have rank : ∀ A ∈ nineFamily, A.card=4 := by decide +kernel
  have inter : ∀ A ∈ nineFamily, ∀ B ∈ nineFamily, ¬Disjoint A B := by decide +kernel
  have avoid : ∀ T ∈ (univ : Finset (Fin 9)).powersetCard 3, ∃ E ∈ nineFamily, Disjoint T E := by decide +kernel
  refine ⟨⟨rank,fun _ ha _ hb => inter _ ha _ hb,?_⟩,by decide +kernel⟩
  intro D cov
  by_contra! h
  obtain ⟨T,inc,sub,cnt⟩ := exists_subsuperset_card_eq (subset_univ D) (by omega : D.card≤3)
    (by decide : 3≤(univ : Finset (Fin 9)).card)
  obtain ⟨E,he,dis⟩ := avoid _ (mem_powersetCard.mpr ⟨sub,cnt⟩)
  obtain ⟨x,hx,hE⟩ := cov _ he
  exact disjoint_left.mp dis (inc hx) hE

end Tau4Covering
