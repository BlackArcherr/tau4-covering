module

public import Tau4Covering.HigherCover
public import Tau4Covering.ExampleCounts

/-! # The complement-of-incidence types of Appendix Г.1 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def missedIndices {m : ℕ} (E : Fin m → Finset α) (x : α) : Finset (Fin m) := univ.filter (fun i => x ∉ E i)
def missedTypes {m : ℕ} (V : Finset α) (E : Fin m → Finset α) := V.image (missedIndices E)

/-- (Т1). A set of points fails to cover exactly when their missed-index
sets share an edge index. This includes the empty set of points. -/
theorem missed_indices_cover {m : ℕ} (E : Fin m → Finset α) (D : Finset α) :
    ¬Covers (univ.image E) D ↔ ∃ i, ∀ x ∈ D,i ∈ missedIndices E x := by
  constructor
  · intro no
    by_contra! h
    apply no; intro A hA; obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨x,hx,miss⟩ := h i
    exact ⟨x,hx,by simpa [missedIndices] using miss⟩
  · rintro ⟨i,skip⟩ cov
    obtain ⟨x,hx,hit⟩ := cov _ (mem_image_of_mem E (mem_univ i))
    have no := skip _ hx
    simp [missedIndices,hit] at no

theorem missed_indices_threshold {m t : ℕ} (E : Fin m → Finset α) :
    CoverAtLeast (univ.image E) t ↔ ∀ D : Finset α,D.card<t → ∃ i, ∀ x ∈ D,i ∈ missedIndices E x := by
  constructor
  · intro lower D small; apply (missed_indices_cover E D).mp
    exact fun cov => (Nat.not_lt_of_ge (lower D cov)) small
  · intro condition D cov; by_contra! small
    exact (missed_indices_cover E D).mpr (condition _ small) cov

/-- (Т2). Pairwise intersections of rows mean that no pair of row indices
can cover the complement types. -/
theorem missed_types_intersect {m : ℕ} (hm : 2≤m) (V : Finset α) (E : Fin m → Finset α)
    (sub : ∀ i,E i ⊆ V) :
    ((univ.image E : Family α) : Set (Finset α)).Intersecting ↔ CoverAtLeast (missedTypes V E) 3 := by
  have row i : E i ∈ univ.image E := mem_image_of_mem E (mem_univ _)
  constructor
  · intro hi
    apply core_of_pair_tests (V := univ) (by simpa using hm) (fun _ _ => subset_univ _)
    intro i _ j _
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (hi (row i) (row j))
    exact ⟨missedIndices E x,mem_image_of_mem _ (sub i hx),by simpa [missedIndices] using hx,by simpa [missedIndices] using hy⟩
  · intro ht A ha B hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha; obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    intro dis
    have cov : Covers (missedTypes V E) {i,j} := by
      intro S hS; obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
      by_cases a : x ∈ E i
      · exact ⟨j,by simp,by simp [missedIndices,disjoint_left.mp dis a]⟩
      · exact ⟨i,by simp,by simp [missedIndices,a]⟩
    have low := ht _ cov; have cap := card_le_two (a := i) (b := j); omega

/-- Group the edges in pairs and choose a point from each intersection. -/
theorem cover_by_pairs (F : Family α) (int : (F : Set (Finset α)).Intersecting) :
    ∃ D, Covers F D ∧ 2*D.card≤F.card+1 := by
  by_cases sm : F.card≤1
  · obtain emp | ⟨A,hA⟩ := F.eq_empty_or_nonempty
    · exact ⟨∅,by simp [emp,Covers],by simp [emp]⟩
    · have pos := card_pos.mpr ⟨A,hA⟩
      obtain ⟨B,e⟩ := card_eq_one.mp (by omega : F.card=1)
      have hB : B ∈ F := by simp [e]
      obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (int hB hB)
      exact ⟨{x},by simp [e,Covers,hx],by simp [e]⟩
  · obtain ⟨A,hA,B,hB,ab⟩ := one_lt_card.mp (by omega : 1<F.card)
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp (int hA hB)
    let G := (F.erase A).erase B
    have sub : G ⊆ F := (erase_subset ..).trans (erase_subset ..)
    have g : G.card=F.card-2 := by
      simp only [G,card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hB⟩),card_erase_of_mem hA]; omega
    obtain ⟨D,cov,price⟩ := cover_by_pairs G (fun E he Q hq => int (sub he) (sub hq))
    refine ⟨insert x D,?_,by have h := card_insert_le x D; omega⟩
    intro E hE
    by_cases ea : E=A
    · exact ⟨x,mem_insert_self ..,ea ▸ hx⟩
    by_cases eb : E=B
    · exact ⟨x,mem_insert_self ..,eb ▸ hx'⟩
    obtain ⟨a,ma,me⟩ := cov E (mem_erase.mpr ⟨eb,mem_erase.mpr ⟨ea,hE⟩⟩)
    exact ⟨a,mem_insert_of_mem ma,me⟩
termination_by F.card
decreasing_by
  rw [card_erase_of_mem (mem_erase.mpr ⟨ab.symm,hB⟩),card_erase_of_mem hA]; omega

/-- (Т3) for arbitrary covering number t. -/
theorem missed_types_degree {t : ℕ} (F : Family α) (ht : 1≤t) (int : (F : Set (Finset α)).Intersecting)
    (cov : CoverAtLeast F t) (x : α) : 2*t-3≤(away F x).card := by
  have lower : CoverAtLeast (away F x) (t-1) := coverAtLeast_away (by rwa [show t-1+1=t by omega])
  obtain ⟨D,cd,price⟩ := cover_by_pairs (away F x) (fun A hA B hB => int (mem_away.mp hA).1 (mem_away.mp hB).1)
  have := lower D cd; omega

end Tau4Covering
