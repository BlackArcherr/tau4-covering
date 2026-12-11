module

public import Tau4Covering.OrderedParts
public import Tau4Covering.Rigidity

/-! # The combinatorial division into the three defect cases in §§6.1–6.5 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

def OrdinaryPattern (a b c : ℕ) := (1≤a ∧ 2≤c) ∨ (a=0 ∧ ((b=1 ∧ 3≤c) ∨ 2≤b))

theorem OrderedParts.classify {n k cap : ℕ} (x : Fin n) (M : Family (Fin n))
    (p : OrderedParts (univ.erase x) M k cap) (hc : Critical M 3)
    (hs : (M : Set (Finset (Fin n))).Sized k) (hi : (M : Set (Finset (Fin n))).Intersecting)
    (outside : ∀ A ∈ M, x ∉ A) (hk : 3≤k) :
    let V := (univ : Finset (Fin n)).erase x
    let a := k-(heart V p.S).card
    let b := k-(heart V p.T).card
    let c := k-(heart V p.R).card
    (∃ d : Config (Fin n) k, d.center=x ∧ d.core=M) ∨
      (a=0 ∧ b=1 ∧ c=2) ∨ OrdinaryPattern a b c := by
  let V := (univ : Finset (Fin n)).erase x
  let X := heart V p.S; let Y := heart V p.T; let Z := heart V p.R
  let a := k-X.card; let b := k-Y.card; let c := k-Z.card
  change _ ∨ (a=0 ∧ b=1 ∧ c=2) ∨ OrdinaryPattern a b c
  obtain ⟨sM,tM,rM⟩ := members_of_parts p.cover
  have sub (A) (h : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,outside A h⟩
  have base {S : Family (Fin n)} (hS : S ⊆ M) (hne : S.Nonempty) : (heart V S).card ≤ k := by
    obtain ⟨A,ha⟩ := hne
    exact (card_le_card (heart_subset ha)).trans_eq (hs (hS ha))
  have sx : X.card=k-a := by have := base sM p.nonempty.1; dsimp [a,X]; omega
  have sy : Y.card=k-b := by have := base tM p.nonempty.2.1; dsimp [b,Y]; omega
  have sz : Z.card=k-c := by have := base rM p.nonempty.2.2; dsimp [c,Z]; omega
  have hab : a≤b := p.order.1
  have hbc : b≤c := p.order.2
  have petals {S : Family (Fin n)} (hS : S ⊆ M) (hne : S.Nonempty) (h : (heart V S).card=k-1) :=
    one_defect_petals hne (fun E he => sub E (hS he)) (fun E he => hs (hS he))
      (show (heart V S).card+1=k by omega)
  have out (S : Family (Fin n)) : x ∉ heart V S := fun hh => (notMem_erase x univ) (heart_subset_ground V S hh)
  by_cases az : a=0
  · have s0 : X.card=k := by omega
    have eS : p.S={X} := singleton_full_heart p.nonempty.1 (fun _ h => hs (sM h)) s0
    have xM : X ∈ M := sM (by rw [eS]; simp)
    by_cases bz : b=0
    · have t0 : Y.card=k := by omega
      have eT : p.T={Y} := singleton_full_heart p.nonempty.2.1 (fun _ h => hs (tM h)) t0
      have yM : Y ∈ M := tM (by rw [eT]; simp)
      exact False.elim (hi xM yM p.xy)
    by_cases bb : b=1 ∧ c≤2
    · have y1 : Y.card=k-1 := by omega
      by_cases cc : c=1
      · have z1 : Z.card=k-1 := by omega
        obtain ⟨P,hP,eT⟩ := petals tM p.nonempty.2.1 y1
        obtain ⟨Q,hQ,eR⟩ := petals rM p.nonempty.2.2 z1
        have eq : petalEdges Y P ∪ petalEdges Z Q ∪ {X} = M := by
          have h : {X} ∪ petalEdges Y P ∪ petalEdges Z Q = M :=
            (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) eS.symm eT.symm) eR.symm).trans p.cover
          calc
            _ = {X} ∪ petalEdges Y P ∪ petalEdges Z Q := by ac_rfl
            _ = M := h
        exact False.elim (no_single_and_two_petals Y Z X P Q p.yz p.zx p.xy hP hQ (by omega)
          (by rwa [eq]) (by rw [eq]; exact hc.1))
      · exact Or.inr (Or.inl ⟨az,bb.1,by omega⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨az,by omega⟩))
  · by_cases cc : c=1
    · have x1 : X.card=k-1 := by omega
      have y1 : Y.card=k-1 := by omega
      have z1 : Z.card=k-1 := by omega
      obtain ⟨P,hP,eS⟩ := petals sM p.nonempty.1 x1
      obtain ⟨Q,hQ,eT⟩ := petals tM p.nonempty.2.1 y1
      obtain ⟨U,hU,eR⟩ := petals rM p.nonempty.2.2 z1
      have e : petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z U = M :=
        (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) eS.symm eT.symm) eR.symm).trans p.cover
      obtain ⟨d,hx,he⟩ := classify_singleton_petals x X Y Z P Q U p.xy p.yz p.zx x1 y1 z1
        (out _) (out _) (out _) hP hQ hU (by rwa [e]) (by rwa [e])
      exact Or.inl ⟨d,hx,he.trans e⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega⟩))

end Tau4Covering
