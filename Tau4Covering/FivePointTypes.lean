module

public import Tau4Covering.ColumnTypes
public import Tau4Covering.FewEdges

/-! # The pair-block description of arbitrary five-edge cores in Appendix Д.3 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def presentIndices {m : ℕ} (E : Fin m → Finset α) (x : α) : Finset (Fin m) := univ.filter (fun i => x ∈ E i)

/-- Every point of the support has a singleton or pair index type. The pair
block for i,j is exactly their intersection, and every such block is nonempty. -/
theorem five_edge_types {k : ℕ} (E : Fin 5 → Finset α) (inj : Function.Injective E) (rank : ∀ i,(E i).card=k)
    (hi : ((univ.image E : Family α) : Set (Finset α)).Intersecting) (cov : CoverAtLeast (univ.image E) 3) :
    (∀ x ∈ (univ.image E).biUnion id, (presentIndices E x).card=1 ∨ (presentIndices E x).card=2) ∧
    ∀ i j, i≠j → (E i ∩ E j).Nonempty ∧ (∀ x ∈ E i ∩ E j, presentIndices E x={i,j}) ∧
      distance (E i) (E j)=k-(E i ∩ E j).card ∧ 3≤k-(E i ∩ E j).card := by
  let G := univ.image E
  have five : G.card=5 := by simp [G,card_image_of_injective _ inj]
  have member (i) : E i ∈ G := mem_image_of_mem E (mem_univ i)
  have cap (x : α) : (presentIndices E x).card≤2 := by
    have low := missed_types_degree G (by decide : 1≤3) hi cov x
    have eq : (presentIndices E x).image E=G.filter (x ∈ ·) := by
      ext A
      simp only [presentIndices,G,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨i,h,rfl⟩; exact ⟨⟨i,rfl⟩,h⟩
      · rintro ⟨⟨i,rfl⟩,h⟩; exact ⟨i,h,rfl⟩
    have count := congrArg Finset.card eq
    rw [card_image_of_injective _ inj] at count
    have sum := card_filter_add_card_filter_not (s := G) (fun A => x ∈ A)
    change 3≤(G.filter (fun A => x ∉ A)).card at low; omega
  constructor
  · intro x hx
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    have m : i ∈ presentIndices E x := mem_filter.mpr ⟨mem_univ _,hx⟩
    have lower := card_pos.mpr ⟨i,m⟩; have upper := cap x; omega
  · intro i j ne
    have non := not_disjoint_iff_nonempty_inter.mp (hi (member i) (member j))
    have far := five_edges_far hi cov five (member i) (member j) (fun eq => ne (inj eq))
    have price := card_sdiff_add_card_inter (E j) (E i); rw [rank,inter_comm] at price
    have dist : distance (E i) (E j)=k-(E i ∩ E j).card := by unfold distance; omega
    refine ⟨non,?_,dist,dist ▸ far⟩
    intro x h
    have sub : {i,j} ⊆ presentIndices E x := insert_subset (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp h).1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp h).2⟩))
    exact (eq_of_subset_of_card_le sub (by rw [card_pair ne]; exact cap x)).symm

end Tau4Covering
