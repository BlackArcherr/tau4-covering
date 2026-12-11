module

public import Tau4Covering.ThreeClusters
import Mathlib.Data.Finset.Max

/-! # The three- and four-cluster comparisons in Appendix B -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

theorem sorted_three_by (f : Family α → ℕ) (C : Finset (Family α)) (hc : C.card=3) :
    ∃ S T R, C={S,T,R} ∧ S ≠ T ∧ S ≠ R ∧ T ≠ R ∧ f S ≤ f T ∧ f T ≤ f R := by
  obtain ⟨S,hS,hmin⟩ := exists_min_image C f (card_pos.mp (by omega))
  obtain ⟨T,R,hne,hrem⟩ := card_eq_two.mp (show (C.erase S).card=2 by rw [card_erase_of_mem hS,hc])
  have ht : T ∈ C.erase S := by simp [hrem]
  have hr : R ∈ C.erase S := by simp [hrem]
  have he : C={S,T,R} := by rw [← insert_erase hS,hrem]
  rcases le_total (f T) (f R) with h | h
  · exact ⟨S,T,R,he,(mem_erase.mp ht).1.symm,(mem_erase.mp hr).1.symm,hne,hmin T (mem_erase.mp ht).2,h⟩
  · exact ⟨S,R,T,by rw [he,Finset.pair_comm T R],(mem_erase.mp hr).1.symm,(mem_erase.mp ht).1.symm,
      hne.symm,hmin R (mem_erase.mp hr).2,h⟩

theorem sorted_clusters_three (C : Finset (Family α)) (hc : C.card=3) :
    ∃ S T R, C={S,T,R} ∧ S ≠ T ∧ S ≠ R ∧ T ≠ R ∧ S.card ≤ T.card ∧ T.card ≤ R.card :=
  sorted_three_by Finset.card C hc

theorem sorted_clusters_four (C : Finset (Family α)) (hc : C.card=4) :
    ∃ A B S T, C={A,B,S,T} ∧ A ∉ ({B,S,T} : Finset _) ∧ B ∉ ({S,T} : Finset _) ∧ S ≠ T ∧
      A.card ≤ B.card ∧ B.card ≤ S.card ∧ S.card ≤ T.card := by
  obtain ⟨A,hA,hmin⟩ := exists_min_image C Finset.card (card_pos.mp (by omega))
  obtain ⟨B,S,T,he,hBS,hBT,hST,h₁,h₂⟩ := sorted_clusters_three (C.erase A)
    (by rw [card_erase_of_mem hA,hc])
  have ha : A ∉ ({B,S,T} : Finset _) := by rw [← he]; simp
  have hb : B ∈ C.erase A := by simp [he]
  exact ⟨A,B,S,T,by rw [← insert_erase hA,he],ha,by simp [hBS,hBT],hST,hmin _ (mem_erase.mp hb).2,h₁,h₂⟩

/-- All surviving triples have to be unit pairs. -/
theorem prices_three_of_slacks (S T R : Family α) (m U W E₂ E₃ s t r : ℕ) (starS starT starR : Prop)
    (pS : ClusterPrices S m s U W E₂ E₃ starS) (pT : ClusterPrices T m t U W E₂ E₃ starT)
    (pR : ClusterPrices R m r U W E₂ E₃ starR) (hpos : 0 < S.card)
    (hST : S.card ≤ T.card) (hTR : T.card ≤ R.card)
    (hm : m = S.card+T.card+R.card) (hsing : S.card=1 → T.card=1 → False)
    (hstars : S.card=1 → starT → starR → False)
    (short₂ : s+t+r < 3*U+3*W+E₂) (short₃ : s+t+r < 3*U+3*W+E₃) :
    UnitPair S ∧ UnitPair T ∧ UnitPair R := by
  by_cases hS : S.card=1
  · exfalso
    have hb := pS.base
    have hT : 2 ≤ T.card := by
      by_contra! hsmall
      exact hsing hS (by omega)
    by_cases hT₂ : T.card=2
    · have htp := pT.pair hT
      by_cases hR₂ : R.card=2
      · have hc : m=5 := by omega
        have h₁ := pT.fivePair hc hT
        have h₂ := pR.fivePair hc (by omega)
        omega
      by_cases hR₃ : R.card=3
      · have hc : m=6 := by omega
        have := pR.sixTriple hc (by omega)
        omega
      · have := pR.four (by omega)
        omega
    · by_cases hst : starT
      · have hfirst := pR.beyondStar (by omega) (hstars hS hst)
        have hsecond := pT.triple (by omega)
        omega
      · have hfirst := pT.beyondStar (by omega) hst
        have hsecond := pR.triple (by omega)
        omega
  · have hs : 2 ≤ S.card := by omega
    have ht : 2 ≤ T.card := by omega
    have hr : 2 ≤ R.card := by omega
    have hs' := pS.pair hs
    have ht' := pT.pair ht
    have hr' := pR.pair hr
    refine ⟨?_,?_,?_⟩ <;> by_contra hn
    · have := pS.notUnit hs hn; omega
    · have := pT.notUnit ht hn; omega
    · have := pR.notUnit hr hn; omega

theorem prices_four_of_slacks (A B S T : Family α) (m U W E₂ E₃ a b s t : ℕ)
    (starA starB starS starT : Prop)
    (pA : ClusterPrices A m a U W E₂ E₃ starA) (pB : ClusterPrices B m b U W E₂ E₃ starB)
    (pS : ClusterPrices S m s U W E₂ E₃ starS) (pT : ClusterPrices T m t U W E₂ E₃ starT)
    (hm : m = A.card+B.card+S.card+T.card) (hfive : 5 ≤ m)
    (hAB : A.card ≤ B.card) (hBS : B.card ≤ S.card) (hST : S.card ≤ T.card)
    (pairBudget : a+b+s+t < 4*U+2*W) (fiveBudget : 2*(a+b+s+t)<8*U+3*W+2*E₃)
    (tripleBudget : a+b+s+t < 4*U+W+E₂) : False := by
  have ha := pA.base
  have hb := pB.base
  have hs := pS.base
  by_cases hc : 2 ≤ S.card
  · have h₁ := pS.pair hc
    have h₂ := pT.pair (by omega)
    omega
  by_cases hh : T.card=2
  · have h₁ := pT.fivePair (by omega) (by omega)
    omega
  · have h₁ := pT.triple (by omega)
    omega

theorem prices_three (S T R : Family α) (m U W E₂ E₃ s t r : ℕ) (starS starT starR : Prop)
    (pS : ClusterPrices S m s U W E₂ E₃ starS) (pT : ClusterPrices T m t U W E₂ E₃ starT)
    (pR : ClusterPrices R m r U W E₂ E₃ starR) (hpos : 0 < S.card) (_hU : 0 < U)
    (h₂ : U ≤ 144*E₂) (h₃ : U ≤ 1728*E₃) (hST : S.card ≤ T.card) (hTR : T.card ≤ R.card)
    (hm : m = S.card+T.card+R.card) (hsing : S.card=1 → T.card=1 → False)
    (hstars : S.card=1 → starT → starR → False)
    (budget : 50000*(s+t+r) < 50000*(3*U+3*W)+26*U) :
    UnitPair S ∧ UnitPair T ∧ UnitPair R :=
  prices_three_of_slacks S T R m U W E₂ E₃ s t r starS starT starR pS pT pR hpos hST hTR hm hsing hstars (by omega) (by omega)

theorem prices_four (A B S T : Family α) (m U W E₂ E₃ a b s t : ℕ)
    (starA starB starS starT : Prop)
    (pA : ClusterPrices A m a U W E₂ E₃ starA) (pB : ClusterPrices B m b U W E₂ E₃ starB)
    (pS : ClusterPrices S m s U W E₂ E₃ starS) (pT : ClusterPrices T m t U W E₂ E₃ starT)
    (_hpos : 0 < A.card) (hU : 0 < U) (hW : 1000*(2*W) ≤ 1001*U) (h₂ : U ≤ 144*E₂)
    (hm : m = A.card+B.card+S.card+T.card) (hfive : 5 ≤ m)
    (hAB : A.card ≤ B.card) (hBS : B.card ≤ S.card) (hST : S.card ≤ T.card)
    (budget : 50000*(a+b+s+t) < 50000*(3*U+3*W)+26*U) : False :=
  prices_four_of_slacks A B S T m U W E₂ E₃ a b s t starA starB starS starT pA pB pS pT hm hfive hAB hBS hST (by omega) (by omega) (by omega)

end Tau4Covering
