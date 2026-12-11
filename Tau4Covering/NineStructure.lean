module

public import Tau4Covering.FourSets
public import Tau4Covering.Relabel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases

/-! # Reduction of the nine-point upper bound to two finite cases -/

@[expose] public section

namespace Tau4Covering.Nine
open Finset
open scoped Classical
abbrev Point := Fin 9
abbrev Edge := Finset Point
def triples : Family Point := univ.powersetCard 3
def quads : Family Point := univ.powersetCard 4
def fan (F : Family Point) (T : Edge) := (univ \ T).filter (fun x => insert x T ∈ F)
def degree (F : Family Point) (T : Edge) := (F.filter (T ⊆ ·)).card

private theorem fan_degree (F : Family Point) (sz : (F : Set Edge).Sized 4) {T : Edge} (ht : T.card=3) :
    (fan F T).card=degree F T := by
  let f (x : Point) := insert x T
  have eq : (fan F T).image f=F.filter (T ⊆ ·) := by
    ext A; constructor
    · intro h; obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,subset_insert ..⟩
    · intro h; obtain ⟨hF,sub⟩ := mem_filter.mp h
      have m := card_sdiff_add_card_eq_card sub
      rw [sz hF,ht] at m
      obtain ⟨x,one⟩ := card_eq_one.mp (by omega : (A \ T).card=1)
      have xm : x ∈ A \ T := by simp [one]
      have e : f x=A := by
        ext y; simp only [f,mem_insert]; have := mem_sdiff (s := A) (t := T) (a := y); grind
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp xm).2⟩,(show f x ∈ F from e ▸ hF)⟩,e⟩
  have inj : Set.InjOn f (↑(fan F T)) := by
    intro x hx y hy e
    have h : x ∈ f y := e ▸ mem_insert_self ..
    exact (mem_insert.mp h).resolve_right (mem_sdiff.mp (mem_filter.mp hx).1).2
  rw [← card_image_of_injOn inj,eq]; rfl

private theorem degree_point (F : Family Point) (sz : (F : Set Edge).Sized 4)
    (low : ∀ T ∈ triples, degree F T≤2) (x : Point) : (F.filter (x ∈ ·)).card≤18 := by
  let A := triples.filter (x ∈ ·); let H := F.filter (x ∈ ·)
  have sizeA : A.card=28 := by
    have all : ∀ y : Point,(triples.filter (y ∈ ·)).card=28 := by decide +kernel
    exact all x
  have countE (E : Edge) (hE : E ∈ H) : (A.filter (· ⊆ E)).card=3 := by
    have all : ∀ y : Point, ∀ E ∈ quads, y ∈ E → ((triples.filter (y ∈ ·)).filter (· ⊆ E)).card=3 := by decide +kernel
    exact all x E (mem_powersetCard.mpr ⟨subset_univ _,sz (mem_filter.mp hE).1⟩) (mem_filter.mp hE).2
  have countT (T : Edge) (hT : T ∈ A) : (H.filter (T ⊆ ·)).card≤2 := by
    have sub : H.filter (T ⊆ ·) ⊆ F.filter (T ⊆ ·) := by
      intro E h; exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact (card_le_card sub).trans (low T (mem_filter.mp hT).1)
  have eq : ∑ E ∈ H,(A.filter (· ⊆ E)).card=∑ T ∈ A,(H.filter (T ⊆ ·)).card := by
    simp_rw [card_filter]; rw [sum_comm]
  rw [sum_const_nat countE] at eq
  have bound := sum_le_sum countT; rw [sum_const_nat (fun _ _ => rfl),sizeA] at bound
  have m : H.card*3 ≤ 56 := eq.trans_le bound
  change H.card≤18; omega

/-- Some triple has at least three extensions in any family of size 42 or more.
A maximum triple has at most four extensions, all in a single edge disjoint from it. -/
theorem maximal_fan (F : Family Point) (ok : FourAdmissible 9 F) (big : 42≤F.card) :
    ∃ T ∈ triples, ∃ E ∈ F, Disjoint T E ∧ fan F T ⊆ E ∧
      ((fan F T).card=3 ∨ (fan F T).card=4) ∧ ∀ S ∈ triples, degree F S ≤ (fan F T).card := by
  obtain ⟨T,ht,max⟩ := exists_max_image triples (degree F) (by decide : triples.Nonempty)
  have szT := (mem_powersetCard.mp ht).2
  have high : 3≤degree F T := by
    by_contra! h
    have bound := sum_le_sum (s := (univ : Finset Point)) (fun x _ => degree_point F ok.1 (fun S hs => (max _ hs).trans (by omega)) x)
    have count : (∑ x : Point,(F.filter (x ∈ ·)).card)=4*F.card := by
      simp_rw [card_filter]; rw [sum_comm]
      have row (E : Edge) (hE : E ∈ F) : (∑ x : Point, if x ∈ E then 1 else 0)=4 := by
        simpa [sum_boole] using ok.1 hE
      rw [sum_const_nat row,Nat.mul_comm]
    rw [count,sum_const_nat (fun _ _ => rfl),card_univ,Fintype.card_fin] at bound; omega
  obtain ⟨E,hE,dis⟩ : ∃ E ∈ F, Disjoint T E := by
    by_contra! h
    have cover : Covers F T := fun A ha => not_disjoint_iff.mp (h A ha)
    have := ok.2.2 _ cover; omega
  have sub : fan F T ⊆ E := by
    intro a ha
    obtain ⟨z,hz,hE'⟩ := not_disjoint_iff.mp (ok.2.1 (mem_filter.mp ha).2 hE)
    exact (mem_insert.mp hz).elim (fun e => e ▸ hE') (fun hzT => False.elim (disjoint_left.mp dis hzT hE'))
  have upper := card_le_card sub; rw [ok.1 hE] at upper
  have eq := fan_degree F ok.1 szT
  exact ⟨T,ht,E,hE,dis,sub,by omega,fun S h => (max S h).trans_eq eq.symm⟩

end Tau4Covering.Nine
