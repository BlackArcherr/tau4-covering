module

public import Tau4Covering.ClusterAccuracy

/-! # The eight possibilities for critical clusters (Lemma Б.10) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def FarPair (S : Family α) := S.card=2 ∧ ∀ A ∈ S, ∀ B ∈ S, A≠B → 3≤distance A B

/-- Among triples the listed shapes have a middle edge at distance one from
both other edges. Larger clusters are always outside the manuscript's list. -/
def OffList (S : Family α) := 4 ≤ S.card ∨ (S.card=3 ∧ ∀ A ∈ S, ∀ B ∈ S, ∀ D ∈ S,
  A ≠ B → A ≠ D → B ≠ D → ¬(distance A B=1 ∧ distance A D=1))

def StarTriple (V : Finset α) (k : ℕ) (S : Family α) :=
  S.card=3 ∧ k ≤ (heart V S).card+1

inductive ClusterShape (V : Finset α) (k : ℕ) (C : Finset (Family α)) : Prop
  | five (h : 5≤C.card)
  | fourTwo (h : C.card=4) (S T : Family α) (hs : S ∈ C) (ht : T ∈ C) (ne : S≠T)
      (s : 2≤S.card) (t : 2≤T.card)
  | fourSingle (h : C.card=4) (A B S T : Family α) (eq : C={A,B,S,T})
      (a : A.card=1) (b : B.card=1) (s : S.card=1) (t : 2≤T.card) (nonunit : ¬UnitPair T)
  | threeMany (h : C.card=3) (nonempty : ∀ S ∈ C, 2≤S.card) (nonunit : ¬∀ S ∈ C, UnitPair S)
  | threeFar (h : C.card=3) (S T R : Family α) (eq : C={S,T,R}) (s : S.card=1) (t : FarPair T) (r : FarPair R)
  | threeOffList (h : C.card=3) (S T R : Family α) (eq : C={S,T,R}) (s : S.card=1) (t : T.card=2) (r : OffList R)
  | threeLarge (h : C.card=3) (S T R : Family α) (eq : C={S,T,R}) (s : S.card=1) (t : 3≤T.card)
      (r : 3≤R.card) (stars : ¬(StarTriple V k T ∧ StarTriple V k R))
  | threePairs (h : C.card=3) (pairs : ∀ S ∈ C, UnitPair S)

/-- The eight cases depend only on the partition, the nonempty common
intersections and the critical core. -/
theorem critical_cluster_shapes (V : Finset α) (M : Family α) (C : Finset (Family α)) {k : ℕ}
    (hk : 3≤k) (sz : (M : Set (Finset α)).Sized k) (hi : (M : Set (Finset α)).Intersecting)
    (crit : Critical M 3) (sub : ∀ A ∈ M, A ⊆ V) (eq : C.biUnion id=M)
    (dis : (C : Set (Family α)).PairwiseDisjoint id) (nonempty : ∀ S ∈ C, S.Nonempty)
    (hearts : ∀ S ∈ C, (heart V S).Nonempty) : ClusterShape V k C := by
  have min := cluster_count_of_hearts V C (eq.symm ▸ crit.1) hearts
  have incl (S) (hs : S ∈ C) : S ⊆ M := fun E h => eq ▸ mem_biUnion.mpr ⟨S,hs,h⟩
  have counts := card_biUnion dis
  rw [eq] at counts
  have pos (S) (h : S ∈ C) := card_pos.mpr (nonempty _ h)
  by_cases many : 5≤C.card
  · exact .five many
  by_cases four : C.card=4
  · obtain ⟨A,B,S,T,e,ha,hb,st,ab,bs,sT⟩ := sorted_clusters_four C four
    have memS : S ∈ C := by simp [e]
    have memT : T ∈ C := by simp [e]
    by_cases two : 2≤S.card
    · exact .fourTwo four S T memS memT st two (two.trans sT)
    have ap := pos A (by simp [e])
    have bp := pos B (by simp [e])
    have sp := pos S memS
    have sum := counts
    rw [e] at sum
    have ns : S ∉ ({T} : Finset _) := by simp [st]
    simp only [sum_insert ha,sum_insert hb,sum_insert ns,sum_singleton,id_eq] at sum
    have five := at_least_five hi crit.1
    refine .fourSingle four A B S T e (by omega) (by omega) (by omega) (by omega) ?_
    rintro ⟨U,W,hT,h₁⟩
    have ne : U≠W := by intro he; simp [he,distance] at h₁
    have tcard : T.card=2 := by rw [hT,card_pair ne]
    have far := five_edges_far hi crit.1 (by omega) (incl T memT (by simp [hT] : U ∈ T))
      (incl T memT (by simp [hT] : W ∈ T)) ne
    omega
  have three : C.card=3 := by omega
  obtain ⟨S,T,R,e,st,sr,tr,ord₁,ord₂⟩ := sorted_clusters_three C three
  have sm : S ∈ C := by simp [e]
  have tm : T ∈ C := by simp [e]
  have rm : R ∈ C := by simp [e]
  have sum := counts; rw [e] at sum
  have ns : S ∉ ({T,R} : Finset _) := by simp [st,sr]
  have nt : T ∉ ({R} : Finset _) := by simp [tr]
  simp only [sum_insert ns,sum_insert nt,sum_singleton,id_eq] at sum
  by_cases allMany : 2≤S.card
  · by_cases units : ∀ A ∈ C, UnitPair A
    · exact .threePairs three units
    · apply ClusterShape.threeMany three _ units
      intro A h; rw [e] at h; simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> omega
  have one : S.card=1 := by have := pos S sm; omega
  have cover : S ∪ T ∪ R=M := by simpa [e,union_assoc] using eq
  have inter : ((S ∪ T ∪ R : Family α) : Set (Finset α)).Intersecting := cover ▸ hi
  have cov : CoverAtLeast (S ∪ T ∪ R) 3 := cover ▸ crit.1
  have vSup : ∀ A ∈ S ∪ T ∪ R, A ⊆ V := fun A h => sub A (cover ▸ h)
  have noTwo := not_two_singletons inter cov (hearts R rm) vSup one
  have two : 2≤T.card := by
    by_contra! h
    exact noTwo (by omega)
  by_cases pair : T.card=2
  · by_cases other : R.card=2
    · have m5 : M.card=5 := by omega
      exact .threeFar three S T R e one ⟨pair,fun A h B h' ne => five_edges_far hi crit.1 m5 (incl _ tm h) (incl _ tm h') ne⟩
        ⟨other,fun A h B h' ne => five_edges_far hi crit.1 m5 (incl _ rm h) (incl _ rm h') ne⟩
    · apply ClusterShape.threeOffList three S T R e one pair
      by_cases large : 4≤R.card
      · exact Or.inl large
      · refine Or.inr ⟨by omega,?_⟩
        rintro A hA B hB D hD ab ad bd ⟨d₁,d₂⟩
        have a := incl _ rm hA; have b := incl _ rm hB; have d := incl _ rm hD
        apply six_edges_no_middle hi crit.1 (by omega) (sub _ a) a b d ab ad bd
          ((sz a).trans (sz b).symm) ((sz a).trans (sz d).symm) (by rw [sz a]; omega) d₁ d₂
  · refine .threeLarge three S T R e one (by omega) (by omega) ?_
    rintro ⟨starT,starR⟩
    exact not_single_two_stars (by omega : 2≤k) S T R inter cov (fun A h => sz (cover ▸ h)) vSup
      (fun A h => hearts _ (e ▸ h)) one starT starR

end Tau4Covering
