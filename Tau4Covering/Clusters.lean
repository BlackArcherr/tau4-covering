module

public import Tau4Covering.ClusterLoss
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Clusters of edges and their common intersections -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- A nonempty cluster built by adding one neighbour at a time. -/
inductive Linked (radius : ℕ) : Family α → Prop
  | singleton (A : Finset α) : Linked radius {A}
  | grow {S : Family α} {A B : Finset α} (old : Linked radius S) (fresh : A ∉ S)
      (member : B ∈ S) (near : (B \ A).card ≤ radius) : Linked radius (insert A S)

theorem Linked.nonempty {s : ℕ} {S : Family α} (h : Linked s S) : S.Nonempty := by
  cases h with
  | singleton A => exact singleton_nonempty A
  | grow _ _ _ _ => exact insert_nonempty ..

/-- A partition into clusters, separated in both directions. -/
theorem exists_clusters (M : Family α) (radius : ℕ) {k : ℕ}
    (hs : (M : Set (Finset α)).Sized k) :
    ∃ C : Finset (Family α), C.biUnion id = M ∧ (C : Set (Family α)).PairwiseDisjoint id ∧
      (∀ S ∈ C, Linked radius S) ∧
      ∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ A ∈ S, ∀ B ∈ T, radius < (A \ B).card := by
  classical
  induction M using Finset.strongInductionOn with
  | _ M ih =>
    obtain he | ⟨A,hA⟩ := M.eq_empty_or_nonempty
    · subst M; exact ⟨∅,by simp⟩
    let candidates := M.powerset.filter (fun S => A ∈ S ∧ Linked radius S)
    have hsingle : {A} ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hA), mem_singleton_self _, .singleton A⟩
    obtain ⟨S,hS,hmax⟩ := exists_max_image candidates Finset.card ⟨_,hsingle⟩
    obtain ⟨hSM,haS,hlink⟩ := mem_filter.mp hS
    have sub := mem_powerset.mp hSM
    have hproper : M \ S ⊂ M := ssubset_of_subset_of_ne sdiff_subset (fun e => by
      have hh : A ∈ M \ S := by rwa [e]
      exact (mem_sdiff.mp hh).2 haS)
    obtain ⟨C,hC,hd,hL,hsep⟩ := ih _ hproper (fun _ h => hs (mem_sdiff.mp h).1)
    have hmem {T} (h : T ∈ C) {E} (he : E ∈ T) : E ∈ M \ S := hC ▸ mem_biUnion.mpr ⟨T,h,he⟩
    have hnS : S ∉ C := fun h => (mem_sdiff.mp (hmem h haS)).2 haS
    have hfar {T} (ht : T ∈ C) {D E} (hD : D ∈ S) (hE : E ∈ T) : radius < (D \ E).card := by
      by_contra! hnear
      obtain ⟨hem,hen⟩ := mem_sdiff.mp (hmem ht hE)
      have hcan : insert E S ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hem sub),
        mem_insert_of_mem haS, .grow hlink hen hD hnear⟩
      have hh := hmax _ hcan
      rw [card_insert_of_notMem hen] at hh
      omega
    refine ⟨insert S C, by rw [biUnion_insert, id_eq, hC, union_sdiff_of_subset sub], ?_, ?_, ?_⟩
    · intro T ht R hr hne
      rcases mem_insert.mp ht with hTeq | hTc <;> rcases mem_insert.mp hr with hReq | hRc
      · exact False.elim (hne (hTeq.trans hReq.symm))
      · subst T; exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hmem hRc h')).2 h
      · subst R; exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hmem hTc h)).2 h'
      · exact hd hTc hRc hne
    · intro T h
      rcases mem_insert.mp h with rfl | ht
      · exact hlink
      · exact hL _ ht
    · intro T ht R hr hne D hD E hE
      rcases mem_insert.mp ht with hTeq | hTc <;> rcases mem_insert.mp hr with hReq | hRc
      · exact False.elim (hne (hTeq.trans hReq.symm))
      · subst T; exact hfar hRc hD hE
      · subst R
        have hh := hfar hTc hE hD
        have h₁ := card_sdiff_add_card D E
        have h₂ := card_sdiff_add_card E D
        rw [union_comm E D] at h₂
        have := hs (sub hE)
        have := hs (mem_sdiff.mp (hmem hTc hD)).1
        omega
      · exact hsep _ hTc _ hRc hne _ hD _ hE

/-- The part shared by every edge of a cluster. -/
def heart (V : Finset α) (S : Family α) : Finset α := V.filter (fun x => ∀ A ∈ S, x ∈ A)

theorem heart_subset_ground (V : Finset α) (S : Family α) : heart V S ⊆ V := filter_subset ..

theorem heart_subset {V : Finset α} {S : Family α} {A : Finset α} (ha : A ∈ S) : heart V S ⊆ A :=
  fun _ h => (mem_filter.mp h).2 _ ha

private theorem heart_insert (V A : Finset α) (S : Family α) :
    heart V (insert A S) = heart V S ∩ A := by ext; simp [heart]; tauto

private theorem decrement_average (b r a s : ℕ) (hr : 2 ≤ r) (ha : a ≤ s) :
    a*(b.choose r-(b-s).choose r) ≤ s*(b.choose r-(b-a).choose r) := by
  let f (i : ℕ) := (b-(i+1)).choose (r-1)
  have tel (i : ℕ) : b.choose r - (b-i).choose r = ∑ j ∈ range i, f j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,← ih]
      have h := avoidCount_step b r i hr
      have hu := Nat.choose_le_choose r (Nat.sub_le b i)
      dsimp [f]
      omega
  rw [tel,tel]
  have low : a*f a ≤ ∑ j ∈ range a, f j := by
    have eq := sum_const_nat (s := range a) (f := fun _ => f a) (m := f a) (fun _ _ => rfl)
    rw [card_range] at eq
    rw [← eq]
    apply sum_le_sum
    intro j hj
    exact Nat.choose_le_choose _ (by have := mem_range.mp hj; omega)
  induction s, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    have step : a*f s ≤ ∑ j ∈ range a, f j :=
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega : b-(s+1) ≤ b-(a+1)))).trans low
    rw [sum_range_succ, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ih step

/-- Adding an edge creates losses that hit the previous common intersection. -/
private theorem heart_gain (V A : Finset α) (S : Family α) (r : ℕ) (hAV : A ⊆ V) :
    (misses V r S).card + ((V.card-A.card).choose r -
      (V.card-A.card-(heart V S \ A).card).choose r) ≤ (misses V r (insert A S)).card := by
  let W := V \ A
  let D := heart V S \ A
  have hd : D ⊆ W := fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  let new := W.powersetCard r \ (W \ D).powersetCard r
  have he : new ⊆ misses V r (insert A S) \ misses V r S := by
    intro P hp
    obtain ⟨hw,hd'⟩ := mem_sdiff.mp hp
    obtain ⟨hpW,hc⟩ := mem_powersetCard.mp hw
    have hit : ∃ x ∈ P, x ∈ D := by
      by_contra! h
      exact hd' (mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hpW hx,h x hx⟩,hc⟩)
    obtain ⟨x,hx,hD⟩ := hit
    have cov : Covers S P := fun E hE => ⟨x,hx,heart_subset hE (mem_sdiff.mp hD).1⟩
    refine mem_sdiff.mpr ⟨?_,fun h => (mem_sdiff.mp h).2 <| mem_coversOf.mpr ⟨hpW.trans sdiff_subset,hc,cov⟩⟩
    rw [misses_eq_biUnion]
    exact mem_biUnion.mpr ⟨A,mem_insert_self ..,hw⟩
  have hW : W.card = V.card-A.card := card_sdiff_of_subset hAV
  have incl : (W \ D).powersetCard r ⊆ W.powersetCard r := fun P h =>
    mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans sdiff_subset,(mem_powersetCard.mp h).2⟩
  have hc : new.card = (V.card-A.card).choose r - (V.card-A.card-D.card).choose r := by
    rw [show new.card = _ from card_sdiff_of_subset incl,card_powersetCard,card_powersetCard,card_sdiff_of_subset hd,hW]
  have hh := card_le_card he
  rw [hc,card_sdiff_of_subset (misses_mono (subset_insert ..))] at hh
  dsimp only [D] at hh
  have hm := card_le_card (misses_mono (V := V) (r := r) (subset_insert A S))
  omega

/-- B.5 in integer form. The average decrease of the avoidance counts is
largest on an initial segment, so each lost heart point has a uniform cost. -/
theorem Linked.heart_loss {V : Finset α} {S : Family α} {k r s : ℕ} (h : Linked s S)
    (hr : 2 ≤ r) (hV : ∀ A ∈ S, A ⊆ V) (hk : ∀ A ∈ S, A.card = k) :
    s*(V.card-k).choose r +
      (k-(heart V S).card)*((V.card-k).choose r-(V.card-k-s).choose r) ≤ s*(misses V r S).card := by
  induction h with
  | singleton A =>
    have ha := hV A (mem_singleton_self _)
    have hA := hk A (mem_singleton_self _)
    have he : heart V {A} = A := by ext; simp [heart]; grind
    simp [he,misses_eq_biUnion,card_sdiff_of_subset ha,hA]
  | @grow S A B old fresh hB near ih =>
    have hVs : ∀ E ∈ S, E ⊆ V := fun E he => hV E (mem_insert_of_mem he)
    have hks : ∀ E ∈ S, E.card = k := fun E he => hk E (mem_insert_of_mem he)
    have prev := ih hVs hks
    have hA := hk A (mem_insert_self ..)
    have hh := heart_gain V A S r (hV A (mem_insert_self ..))
    rw [hA] at hh
    have hs : heart V S ⊆ B := heart_subset hB
    have hle : (heart V S \ A).card ≤ s := (card_le_card (Finset.sdiff_subset_sdiff_left A hs)).trans near
    have hdec := decrement_average (V.card-k) r _ s hr hle
    have hheart : (heart V S).card ≤ k := (card_le_card hs).trans_eq (hks B hB)
    have hpart := card_sdiff_add_card_inter (heart V S) A
    rw [heart_insert,show k-(heart V S ∩ A).card = (k-(heart V S).card)+(heart V S \ A).card by omega,
      Nat.add_mul,← Nat.add_assoc]
    exact (Nat.add_le_add prev hdec).trans (by simpa [Nat.mul_add] using Nat.mul_le_mul_left s hh)

end Tau4Covering
