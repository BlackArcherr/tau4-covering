module

public import Tau4Covering.Prices
public import Tau4Covering.Petals

/-! # The combinatorial alternatives for three clusters -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Every cluster with a (k-1)-heart consists of the heart plus single points. -/
theorem petals_of_heart {V : Finset α} {S : Family α} {k : ℕ}
    (hs : ∀ A ∈ S, A.card = k) (hc : (heart V S).card+1 = k) :
    ∃ P, P.card = S.card ∧ S = petalEdges (heart V S) P := by
  let X := heart V S
  let P := S.biUnion (fun A => A \ X)
  have he : ∀ A ∈ S, ∃ z, z ∈ P ∧ A = insert z X := by
    intro A ha
    have hh := card_sdiff_add_card_eq_card (heart_subset (V := V) ha)
    change (A \ X).card + X.card = A.card at hh
    change X.card+1=k at hc
    obtain ⟨z,hz⟩ := card_eq_one.mp (by have := hs A ha; omega : (A \ X).card=1)
    have hzx : z ∈ A \ X := by rw [hz]; simp
    refine ⟨z,mem_biUnion.mpr ⟨A,ha,hzx⟩,?_⟩
    rw [← sdiff_union_of_subset (heart_subset (V := V) ha), hz]
    simp [X]
  have hnot {z} (h : z ∈ P) : z ∉ X := by
    obtain ⟨A,ha,hz⟩ := mem_biUnion.mp h
    exact (mem_sdiff.mp hz).2
  have eq : S = petalEdges X P := by
    ext A
    simp only [petalEdges,mem_image]
    constructor
    · intro ha
      obtain ⟨z,hz,hA⟩ := he A ha
      exact ⟨z,hz,hA.symm⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨B,hB,hzB⟩ := mem_biUnion.mp hz
      have hh : insert z X = B := eq_of_subset_of_card_le
        (insert_subset (mem_sdiff.mp hzB).1 (heart_subset hB)) (by rw [hs _ hB,card_insert_of_notMem (hnot hz),hc])
      rwa [hh]
  refine ⟨P,?_,eq⟩
  have inj : Set.InjOn (fun a => insert a X) (P : Set α) := by
    intro a ha b hb heq
    change insert a X = insert b X at heq
    have hh : a ∈ insert b X := heq ▸ mem_insert_self a X
    exact (mem_insert.mp hh).resolve_right (hnot ha)
  exact (card_image_of_injOn inj).symm.trans (congrArg Finset.card eq.symm)

theorem heart_bound {V : Finset α} {S : Family α} {k : ℕ}
    (hs : ∀ A ∈ S, A.card = k) (hS : 2 ≤ S.card) : (heart V S).card < k := by
  obtain ⟨A,ha,B,hb,hn⟩ := one_lt_card.mp hS
  by_contra! h
  have a := eq_of_subset_of_card_le (heart_subset (V := V) ha) ((hs _ ha).le.trans h)
  have b := eq_of_subset_of_card_le (heart_subset (V := V) hb) ((hs _ hb).le.trans h)
  exact hn (a.symm.trans b)

private theorem unit_heart {V : Finset α} {S : Family α} {k : ℕ}
    (hs : ∀ A ∈ S, A.card = k) (sub : ∀ A ∈ S, A ⊆ V) (hu : UnitPair S) :
    (heart V S).card+1 = k := by
  obtain ⟨A,B,rfl,hd⟩ := hu
  have hin := sub A (by simp)
  have he : heart V {A,B} = B ∩ A := by ext; simp [heart]; grind
  have hh := card_sdiff_add_card_inter B A
  change (B \ A).card = 1 at hd
  rw [he]; have := hs B (by simp); omega

theorem disjoint_hearts {V : Finset α} (S T R : Family α)
    (ht : CoverAtLeast (S ∪ T ∪ R) 3) (hr : (heart V R).Nonempty) :
    Disjoint (heart V S) (heart V T) := by
  obtain ⟨z,hz⟩ := hr
  apply disjoint_left.mpr
  intro y hyS hyT
  have hc : Covers (S ∪ T ∪ R) {y,z} := by
    intro A ha
    rcases mem_union.mp ha with h | h
    · rcases mem_union.mp h with hs | hT
      · exact ⟨y,by simp,heart_subset hs hyS⟩
      · exact ⟨y,by simp,heart_subset hT hyT⟩
    · exact ⟨z,by simp,heart_subset h hz⟩
  have := ht _ hc
  have := card_le_two (a := y) (b := z)
  omega

/-- At most one of three clusters with nonempty hearts can be a singleton. -/
theorem not_two_singletons {V : Finset α} {S T R : Family α}
    (hi : ((S ∪ T ∪ R : Family α) : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast (S ∪ T ∪ R) 3) (hR : (heart V R).Nonempty)
    (sub : ∀ E ∈ S ∪ T ∪ R, E ⊆ V) (hs : S.card=1) (hT : T.card=1) : False := by
  obtain ⟨A,rfl⟩ := card_eq_one.mp hs
  obtain ⟨B,rfl⟩ := card_eq_one.mp hT
  have ha : A ∈ ({A} ∪ {B} ∪ R : Family α) := by simp
  have hb : B ∈ ({A} ∪ {B} ∪ R : Family α) := by simp
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (hi ha hb)
  have hd := disjoint_hearts {A} {B} R ht hR
  have h1 : x ∈ heart V {A} := by simp [heart,hx,sub _ ha hx]
  have h2 : x ∈ heart V {B} := by simp [heart,hy,sub _ hb hy]
  exact disjoint_left.mp hd h1 h2

/-- Three unit pairs in an intersecting critical core give the FOT construction
with exactly the specified centre. -/
theorem unit_pairs_core {n k : ℕ} (x : Fin n) (S T R : Family (Fin n))
    (hi : ((S ∪ T ∪ R : Family (Fin n)) : Set (Finset (Fin n))).Intersecting)
    (ht : Critical (S ∪ T ∪ R) 3) (hs : ∀ A ∈ S ∪ T ∪ R, A.card = k)
    (hout : ∀ A ∈ S ∪ T ∪ R, x ∉ A)
    (he : ∀ U ∈ ({S,T,R} : Finset _), (heart (univ.erase x) U).Nonempty)
    (pS : UnitPair S) (pT : UnitPair T) (pR : UnitPair R) :
    ∃ c : Config (Fin n) k, c.center = x ∧ c.core = S ∪ T ∪ R := by
  let V := (univ : Finset (Fin n)).erase x
  have sel {U : Family (Fin n)} (hU : U ∈ ({S,T,R} : Finset _)) : U ⊆ S ∪ T ∪ R := by
    simp only [mem_insert,mem_singleton] at hU
    rcases hU with rfl | rfl | rfl
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_right
  have data {U : Family (Fin n)} (hU : U ∈ ({S,T,R} : Finset _)) (h : UnitPair U) :
      ∃ P, 2 ≤ P.card ∧ U = petalEdges (heart V U) P ∧ (heart V U).card=k-1 ∧ x ∉ heart V U := by
    have hsize := fun A (ha : A ∈ U) => hs A (sel hU ha)
    have hbase := unit_heart (V := V) hsize (fun A h => subset_erase.mpr ⟨subset_univ _,hout _ (sel hU h)⟩) h
    obtain ⟨P,hP,hE⟩ := petals_of_heart hsize hbase
    obtain ⟨A,B,hab,hd⟩ := h
    have hn : A ≠ B := by rintro rfl; simp [distance] at hd
    refine ⟨P,by rw [hP,hab,card_pair hn],hE,by omega,?_⟩
    intro hx
    exact (notMem_erase x univ) (heart_subset_ground V U hx)
  obtain ⟨P,hp,eqS,hX,hx⟩ := data (by simp : S ∈ ({S,T,R} : Finset _)) pS
  obtain ⟨Q,hq,eqT,hY,hy⟩ := data (by simp : T ∈ ({S,T,R} : Finset _)) pT
  obtain ⟨U,hu,eqR,hZ,hz⟩ := data (by simp : R ∈ ({S,T,R} : Finset _)) pR
  have xy := disjoint_hearts S T R ht.1 (he R (by simp))
  have yz := disjoint_hearts T R S (by simpa only [union_assoc,union_comm,union_left_comm] using ht.1) (he S (by simp))
  have zx := disjoint_hearts R S T (by simpa only [union_assoc,union_comm,union_left_comm] using ht.1) (he T (by simp))
  have e : petalEdges (heart V S) P ∪ petalEdges (heart V T) Q ∪ petalEdges (heart V R) U = S ∪ T ∪ R :=
    congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) eqS.symm eqT.symm) eqR.symm
  obtain ⟨c,hc,hcore⟩ := classify_singleton_petals x _ _ _ P Q U xy yz zx hX hY hZ hx hy hz hp hq hu
    (by rwa [e]) (by rwa [e])
  exact ⟨c,hc,hcore.trans e⟩

/-- The singleton–star–star case is impossible. -/
theorem not_single_two_stars {V : Finset α} {k : ℕ} (hk : 2 ≤ k) (S T R : Family α)
    (hi : ((S ∪ T ∪ R : Family α) : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast (S ∪ T ∪ R) 3) (hs : ∀ A ∈ S ∪ T ∪ R, A.card=k)
    (hV : ∀ A ∈ S ∪ T ∪ R, A ⊆ V)
    (hheart : ∀ U ∈ ({S,T,R} : Finset _), (heart V U).Nonempty)
    (hS : S.card=1) (starT : T.card=3 ∧ k ≤ (heart V T).card+1)
    (starR : R.card=3 ∧ k ≤ (heart V R).card+1) : False := by
  obtain ⟨A,rfl⟩ := card_eq_one.mp hS
  have ha : A ∈ ({A} ∪ T ∪ R : Family α) := by simp
  have hA := hs A ha
  have hVA := hV A ha
  have hhA : heart V {A} = A := by ext; simp [heart]; grind
  have data {U : Family α} (hu : U ⊆ {A} ∪ T ∪ R) (h : U.card=3 ∧ k ≤ (heart V U).card+1) :
      ∃ P, 2 ≤ P.card ∧ U = petalEdges (heart V U) P := by
    have sz := fun B (hb : B ∈ U) => hs B (hu hb)
    have hbound := heart_bound (V := V) sz (by omega)
    obtain ⟨P,hP,eq⟩ := petals_of_heart sz (by omega : (heart V U).card+1=k)
    exact ⟨P,by omega,eq⟩
  obtain ⟨P,hp,heT⟩ := data (subset_union_right.trans subset_union_left) starT
  obtain ⟨Q,hq,heR⟩ := data subset_union_right starR
  have xy := disjoint_hearts T R {A} (by simpa only [union_assoc,union_comm,union_left_comm] using ht) (hheart _ (by simp))
  have yz := disjoint_hearts R {A} T (by simpa only [union_assoc,union_comm,union_left_comm] using ht) (hheart _ (by simp))
  have zx := disjoint_hearts {A} T R ht (hheart _ (by simp))
  rw [hhA] at yz zx
  have e : petalEdges (heart V T) P ∪ petalEdges (heart V R) Q ∪ {A} = {A} ∪ T ∪ R := by
    rw [← heT,← heR]; ac_rfl
  exact no_single_and_two_petals _ _ _ _ _ xy yz zx hp hq (hA ▸ hk) (by rwa [e]) (by rwa [e])

end Tau4Covering
