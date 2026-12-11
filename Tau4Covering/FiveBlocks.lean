module

public import Tau4Covering.ExampleCounts
public import Tau4Covering.IncidenceDesign
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The five-edge construction K₅(t,u,v) of Appendix Д.3 -/

@[expose] public section

namespace Tau4Covering.FiveBlocks
open Finset
open scoped Classical

def labels : Fin 15 → Finset (Fin 5) :=
  ![{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4},{0},{1},{2},{3},{4}]

def weights (k t u v : ℕ) : Fin 15 → ℕ :=
  ![k-3,1,1,1,1,1,1,t,u,v,0,0,k-2-t-u,k-2-t-v,k-2-u-v]

private def rowTypes (i : Fin 5) := univ.filter (fun j : Fin 15 => i ∈ labels j)

private def fibreRow (w : Fin 15 → ℕ) (i : Fin 5) : Finset ((j : Fin 15) × Fin (w j)) :=
  (rowTypes i).sigma fun _ => univ

private theorem mem_row {w : Fin 15 → ℕ} (p : (j : Fin 15) × Fin (w j)) (i : Fin 5) :
    p ∈ fibreRow w i ↔ i ∈ labels p.1 := by simp [fibreRow,rowTypes,mem_sigma]

private theorem pair_count (w : Fin 15 → ℕ) (i j : Fin 5) :
    (fibreRow w i ∩ fibreRow w j).card=∑ a : Fin 15, if i ∈ labels a ∧ j ∈ labels a then w a else 0 := by
  have e : fibreRow w i ∩ fibreRow w j =
      ((univ : Finset (Fin 15)).filter (fun a => i ∈ labels a ∧ j ∈ labels a)).sigma (fun a => (univ : Finset (Fin (w a)))) := by
    ext x; simp [mem_row,mem_sigma]
  rw [e,card_sigma,sum_filter]; simp

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
/-- All feasible parameters give the stated pair blocks and support size. -/
theorem realize {k t u v : ℕ} (hk : 4≤k) (t₀ : 0<t) (u₀ : 0<u) (v₀ : 0<v)
    (tu : t+u+2≤k) (tv : t+v+2≤k) (uv : u+v+2≤k) :
    let N := 4*k-3-(t+u+v)
    ∃ E : Fin 5 → Finset (Fin N), Function.Injective E ∧
      (∀ i, (E i).card=k) ∧ ((univ.image E : Family (Fin N)) : Set (Finset (Fin N))).Intersecting ∧
      CoverAtLeast (univ.image E) 3 ∧ (∃ D, D.card=3 ∧ Covers (univ.image E) D) ∧
      (univ.image E).biUnion id=univ ∧
      (∀ i j, (E i ∩ E j).card=∑ a : Fin 15, if i ∈ labels a ∧ j ∈ labels a then weights k t u v a else 0) := by
  let w := weights k t u v
  let W := (j : Fin 15) × Fin (w j)
  let N := 4*k-3-(t+u+v)
  have sizeW : Fintype.card W=N := by
    change Fintype.card ((j : Fin 15) × Fin (w j))=N
    rw [Fintype.card_sigma]; simp [Fin.sum_univ_succ,w,weights,N]; omega
  let f : W ≃ Fin N := Fintype.equivOfCardEq (by simpa using sizeW)
  let E (i : Fin 5) := (fibreRow w i).map f.toEmbedding
  have mem (i : Fin 5) (x : Fin N) : x ∈ E i ↔ i ∈ labels (f.symm x).1 := by
    change x ∈ (fibreRow w i).map f.toEmbedding ↔ _
    rw [mem_map_equiv]; exact mem_row (f.symm x) i
  have count (i j : Fin 5) : (E i ∩ E j).card=∑ a : Fin 15, if i ∈ labels a ∧ j ∈ labels a then w a else 0 := by
    change ((fibreRow w i).map f.toEmbedding ∩ (fibreRow w j).map f.toEmbedding).card=_
    rw [← map_inter,card_map]; exact pair_count w i j
  have rank (i : Fin 5) : (E i).card=k := by
    have h := count i i
    rw [inter_self] at h; rw [h]; fin_cases i <;> simp [Fin.sum_univ_succ,w,weights,labels] <;> omega
  have pos (j : Fin 15) (hj : j.val<10) : 0<w j := by
    fin_cases j <;> simp [w,weights] at * <;> omega
  have point (j : Fin 15) (hj : j.val<10) : ∃ x : Fin N, ∀ i, x ∈ E i ↔ i ∈ labels j := by
    let a : W := ⟨j,⟨0,pos j hj⟩⟩
    exact ⟨f a,fun i => by simpa [a] using mem i (f a)⟩
  have sep : ∀ i j : Fin 5, i≠j → ∃ z : Fin 15,z.val<10 ∧ i ∈ labels z ∧ j ∉ labels z := by decide
  have both : ∀ i j : Fin 5, ∃ z : Fin 15,z.val<10 ∧ i ∈ labels z ∧ j ∈ labels z := by decide
  have pair (i j : Fin 5) : (E i ∩ E j).Nonempty := by
    obtain ⟨z,cap,hi,hj⟩ := both i j; obtain ⟨x,hx⟩ := point z cap
    exact ⟨x,mem_inter.mpr ⟨(hx i).2 hi,(hx j).2 hj⟩⟩
  have inj : Function.Injective E := by
    intro i j eq; by_contra ne; obtain ⟨z,cap,hi,hj⟩ := sep i j ne
    obtain ⟨x,hx⟩ := point z cap
    exact hj ((hx j).1 (eq ▸ (hx i).2 hi))
  let G := univ.image E
  have rowmem (i) : E i ∈ G := mem_image_of_mem E (mem_univ i)
  have noPair : ∀ a b : Fin 15, ∃ i : Fin 5,i ∉ labels a ∧ i ∉ labels b := by decide
  have lower : CoverAtLeast G 3 := core_of_pair_tests (V := univ) (by simp [N]; omega) (fun _ _ => subset_univ _) (by
    intro x _ y _; obtain ⟨i,hx,hy⟩ := noPair (f.symm x).1 (f.symm y).1
    exact ⟨E i,rowmem i,fun h => hx ((mem i x).1 h),fun h => hy ((mem i y).1 h)⟩)
  refine ⟨E,inj,rank,?_,lower,?_,?_,count⟩
  · intro A hA B hB; obtain ⟨i,_,rfl⟩ := mem_image.mp hA; obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    exact not_disjoint_iff.mpr (by simpa [Finset.Nonempty] using pair i j)
  · obtain ⟨a,ma⟩ := point 0 (by decide); obtain ⟨b,mb⟩ := point 7 (by decide); obtain ⟨c,mc⟩ := point 3 (by decide)
    let D : Finset (Fin N) := {a,b,c}
    have cover : Covers G D := by
      intro A h; obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have all : ∀ i : Fin 5,i ∈ labels 0 ∨ i ∈ labels 7 ∨ i ∈ labels 3 := by decide
      rcases all i with h|h|h
      · exact ⟨a,by simp [D],(ma _).2 h⟩
      · exact ⟨b,by simp [D],(mb _).2 h⟩
      · exact ⟨c,by simp [D],(mc _).2 h⟩
    have cap : D.card≤3 := card_le_three
    exact ⟨D,Nat.le_antisymm cap (lower _ cover),cover⟩
  · apply eq_univ_of_forall; intro x
    have used : ∀ j : Fin 15, (labels j).Nonempty := by decide
    obtain ⟨i,hi⟩ := used (f.symm x).1
    exact mem_biUnion.mpr ⟨E i,rowmem i,(mem i x).2 hi⟩

end Tau4Covering.FiveBlocks
