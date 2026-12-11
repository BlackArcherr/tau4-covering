module

public import Tau4Covering.SixDistance
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Preimage

/-! # Realizing weighted point types as ordinary finite set families -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {ι β : Type*}

private def fibre (w : ι → ℕ) (I : Finset ι) : Finset ((i : ι) × Fin (w i)) :=
  I.sigma fun _ => univ

private theorem card_fibre (w : ι → ℕ) (I : Finset ι) :
    (fibre w I).card = ∑ i ∈ I, w i := by simp [fibre,card_sigma]

private theorem mem_fibre (w : ι → ℕ) (I : Finset ι) (x : (i : ι) × Fin (w i)) :
    x ∈ fibre w I ↔ x.1 ∈ I := by simp [fibre]

variable [Fintype ι] [DecidableEq ι] [DecidableEq β]

/-- Every realization preserves the exact intersection counts, including
the sizes of individual rows, as well as the distinctness of the rows. -/
theorem realize_incidence {m : ℕ} (hm : 0 < m) (w : ι → ℕ) (I : Fin m → Finset ι)
    (V : Finset β) (room : (∑ i, w i) ≤ V.card)
    (separate : ∀ i j, i ≠ j → ∃ z ∈ I i, z ∉ I j ∧ 0 < w z)
    (meet : ∀ i j, ∃ z ∈ I i ∩ I j, 0 < w z)
    (miss : ∀ z z' : ι, ∃ i, z ∉ I i ∧ z' ∉ I i) :
    ∃ E : Fin m → Finset β, Function.Injective E ∧ (∀ i, E i ⊆ V) ∧
      (∀ i j, (E i ∩ E j).card = ∑ z ∈ I i ∩ I j, w z) ∧
      (∀ z, 0 < w z → ∃ x ∈ V, ∀ i, x ∈ E i ↔ z ∈ I i) ∧
      ((univ.image E : Family β) : Set (Finset β)).Intersecting ∧ CoverAtLeast (univ.image E) 3 := by
  let W := (z : ι) × Fin (w z)
  have sizeW : Fintype.card W ≤ Fintype.card ↥V := by simpa [W,Fintype.card_sigma] using room
  obtain ⟨e⟩ : Nonempty (W ↪ ↥V) := Function.Embedding.nonempty_iff_card_le.mpr sizeW
  let f : W ↪ β := e.trans (Function.Embedding.subtype (· ∈ V))
  let E (i : Fin m) := (fibre w (I i)).map f
  have membership (z : W) (i : Fin m) : f z ∈ E i ↔ z.1 ∈ I i := by
    simpa only [E,mem_map'] using mem_fibre w (I i) z
  have sub (i : Fin m) : E i ⊆ V := by
    intro x h; obtain ⟨z,_,rfl⟩ := mem_map.mp h; exact (e z).property
  have inter (i j : Fin m) : E i ∩ E j = (fibre w (I i ∩ I j)).map f := by
    rw [← map_inter]
    congr 1
    ext x
    rw [mem_inter,mem_fibre w (I i) x,mem_fibre w (I j) x,mem_fibre w (I i ∩ I j) x,mem_inter]
  have eqcount (i j : Fin m) : (E i ∩ E j).card = ∑ z ∈ I i ∩ I j, w z := by
    rw [inter,card_map,card_fibre]
  refine ⟨E,?_,sub,eqcount,?_,?_,?_⟩
  · intro i j he; by_contra hn
    obtain ⟨z,hz,hz',pos⟩ := separate i j hn
    let x : W := ⟨z,⟨0,pos⟩⟩
    exact hz' ((membership x j).mp (he ▸ (membership x i).mpr hz))
  · intro z hz
    let x : W := ⟨z,⟨0,hz⟩⟩
    exact ⟨f x,(e x).property,membership x⟩
  · intro A hA B hB
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    obtain ⟨z,hz,pos⟩ := meet i j
    let x : W := ⟨z,⟨0,pos⟩⟩
    exact not_disjoint_iff.mpr ⟨f x,(membership x i).mpr (mem_inter.mp hz).1,(membership x j).mpr (mem_inter.mp hz).2⟩
  · intro D hD
    let P := (univ : Finset W).filter (fun x => f x ∈ D)
    let T := P.image Sigma.fst
    have PD : P.map f ⊆ D := by intro x h; obtain ⟨u,hu,rfl⟩ := mem_map.mp h; exact (mem_filter.mp hu).2
    have cardT := card_image_le (s := P) (f := Sigma.fst)
    have bound := card_le_card PD
    rw [card_map] at bound
    have cover (i : Fin m) : ∃ z ∈ T, z ∈ I i := by
      obtain ⟨x,hx,hxE⟩ := hD _ (mem_image_of_mem E (mem_univ i))
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hxE
      exact ⟨u.1,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hx⟩),(mem_fibre ..).mp hu⟩
    by_contra! hsmall
    have sizeT : T.card ≤ 2 := by change T.card ≤ P.card at cardT; omega
    obtain ⟨z,hz,_⟩ := cover ⟨0,hm⟩
    by_cases one : T.card=1
    · obtain ⟨a,he⟩ := card_eq_one.mp one
      obtain ⟨i,hi,_⟩ := miss a a
      obtain ⟨b,hb,hb'⟩ := cover i
      exact hi (mem_singleton.mp (he ▸ hb) ▸ hb')
    · have hpos := card_pos.mpr ⟨z,hz⟩
      obtain ⟨a,b,_,he⟩ := card_eq_two.mp (by omega : T.card=2)
      obtain ⟨i,hi,hj⟩ := miss a b
      obtain ⟨u,hu,hu'⟩ := cover i
      rw [he] at hu; simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl <;> contradiction

end Tau4Covering
