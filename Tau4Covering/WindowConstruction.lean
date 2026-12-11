module

public import Tau4Covering.IncidenceDesign
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Six-edge window constructions and the endpoint where the formula breaks -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private def sharpRows : Fin 6 → Finset (Fin 8)
  | 0 => {0,1,4}
  | 1 => {0,1,5,6}
  | 2 => {0,2,3,6}
  | 3 => {1,2,3}
  | 4 => {2,4,5,7}
  | 5 => {3,4,5,6,7}

private def sharpWeights (s d v : ℕ) : Fin 8 → ℕ
  | 0 => d+2*s-v
  | 1 => d+2*s
  | 2 => d+s
  | 3 => d+s-v
  | 4 => d
  | 5 => d-v
  | 6 => v
  | 7 => 3*s

/-- Proposition В.6. A six-edge intersecting core of covering number exactly
three realizes the rounded distance bound. The selected ground may contain
additional isolated points. -/
theorem sharp_six_construction {β : Type*} [DecidableEq β] (V : Finset β) {k s : ℕ}
    (room : 2*k+s ≤ V.card) (hr : 4*s+3 ≤ k) (except : k ≠ 4*s+4) :
    ∃ (F : Family β) (A B : Finset β), F.card=6 ∧ (∀ D ∈ F, D ⊆ V) ∧
      (F : Set (Finset β)).Sized k ∧ (F : Set (Finset β)).Intersecting ∧ CoverAtLeast F 3 ∧
      (∃ C, C.card=3 ∧ Covers F C) ∧ A ∈ F ∧ B ∈ F ∧ A ≠ B ∧
      distance A B = (k-4*s+2)/3 := by
  let d := (k-4*s+2)/3
  let v := 3*d-(k-4*s)
  let w := sharpWeights s d v
  have hd : v < d := by dsimp [v,d]; omega
  have repr : k+v = 3*d+4*s := by dsimp [v,d]; omega
  have wroom : (∑ i, w i) ≤ V.card := by
    simp [Fin.sum_univ_succ,w,sharpWeights,Fin.succ]; omega
  have pos (j : Fin 8) (h : j.val < 6) : 0 < w j := by
    fin_cases j <;> simp_all [w,sharpWeights] <;> omega
  have sep : ∀ i j : Fin 6, i ≠ j → ∃ z ∈ sharpRows i, z ∉ sharpRows j ∧ z.val<6 := by decide
  have meet : ∀ i j : Fin 6, ∃ z ∈ sharpRows i ∩ sharpRows j, z.val<6 := by decide
  have miss : ∀ z z' : Fin 8, ∃ i, z ∉ sharpRows i ∧ z' ∉ sharpRows i := by decide
  obtain ⟨E,inj,sub,count,wit,hi,ht⟩ := realize_incidence (by decide : 0 < 6) w sharpRows V wroom
    (by intro i j h; obtain ⟨z,ha,hb,hz⟩ := sep i j h; exact ⟨z,ha,hb,pos z hz⟩)
    (by intro i j; obtain ⟨z,ha,hz⟩ := meet i j; exact ⟨z,ha,pos z hz⟩) miss
  let F := univ.image E
  have mem (i : Fin 6) : E i ∈ F := mem_image_of_mem E (mem_univ i)
  have size (i : Fin 6) : (E i).card = k := by
    have hc := count i i
    rw [inter_self,inter_self] at hc
    rw [hc]
    fin_cases i <;> norm_num [sharpRows,w,sharpWeights,Finset.sum_insert] <;> omega
  obtain ⟨x,_,hx⟩ := wit 1 (pos _ (by decide))
  obtain ⟨y,_,hy⟩ := wit 2 (pos _ (by decide))
  obtain ⟨z,_,hz⟩ := wit 4 (pos _ (by decide))
  have cover : Covers F {x,y,z} := by
    intro D hD; obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    have all : ∀ i, 1 ∈ sharpRows i ∨ 2 ∈ sharpRows i ∨ 4 ∈ sharpRows i := by decide
    rcases all i with h|h|h
    · exact ⟨x,by simp,(hx i).mpr h⟩
    · exact ⟨y,by simp,(hy i).mpr h⟩
    · exact ⟨z,by simp,(hz i).mpr h⟩
  have maxThree : ({x,y,z} : Finset β).card ≤ 3 := card_le_three
  refine ⟨F,E 0,E 1,by simp [F,card_image_of_injective _ inj],?_,?_,hi,ht,
    ⟨_,maxThree.antisymm (ht _ cover),cover⟩,mem _,mem _,inj.ne (by decide),?_⟩
  · intro D hD; obtain ⟨i,_,rfl⟩ := mem_image.mp hD; exact sub i
  · intro D hD; obtain ⟨i,_,rfl⟩ := mem_image.mp hD; exact size i
  have pair := count 1 0
  rw [show sharpRows 1 ∩ sharpRows 0 = ({0,1} : Finset (Fin 8)) by decide] at pair
  norm_num [w,sharpWeights,Finset.sum_insert] at pair
  have h := card_sdiff_add_card_inter (E 1) (E 0)
  rw [size,pair] at h
  change ((E 1) \ (E 0)).card = d
  omega

end Tau4Covering
