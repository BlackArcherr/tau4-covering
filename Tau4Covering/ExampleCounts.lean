module

public import Tau4Covering.Loss
public import Tau4Covering.NewtonStream

/-! # Exact counting for the explicit examples in Appendix Д -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Inclusion-exclusion over the rows, with exact binomials at the leaves. -/
def countRowCovers (r : ℕ) (rows : List (Finset α)) (V : Finset α) : ℕ :=
  match rows with
  | [] => Newton.fastChoose V.card r
  | E::es => countRowCovers r es V - countRowCovers r es (V \ E)

theorem countRowCovers_correct (r : ℕ) (rows : List (Finset α)) (V : Finset α) :
    countRowCovers r rows V=(coversOf V r rows.toFinset).card := by
  induction rows generalizing V with
  | nil =>
    have e : coversOf V r (∅ : Family α)=V.powersetCard r := by
      ext D; simp [mem_coversOf,mem_powersetCard,Covers]
    simp [countRowCovers,Newton.fastChoose_correct,e]
  | cons E es ih =>
    let F := coversOf V r es.toFinset
    have split := card_filter_add_card_filter_not (s := F) (fun D => Disjoint D E)
    have no : F.filter (fun D => Disjoint D E)=coversOf (V \ E) r es.toFinset := by
      ext D
      simp only [F,mem_filter,mem_coversOf,disjoint_left,subset_iff,mem_sdiff]
      grind
    have yes : F.filter (fun D => ¬Disjoint D E)=coversOf V r (insert E es.toFinset) := by
      ext D
      simp [F,not_disjoint_iff,Covers,and_left_comm,and_comm]
    rw [no,yes] at split
    simp only [countRowCovers,List.toFinset_cons,ih]
    dsimp [F] at split
    omega

/-- Avoidance loss less the number of core edges, as in the table. -/
def exampleDeficit (N r : ℕ) (rows : List (Finset ℕ)) :=
  Newton.fastChoose N r-countRowCovers r rows (range N)-rows.toFinset.card

theorem exampleDeficit_correct (N r : ℕ) (rows : List (Finset ℕ)) :
    exampleDeficit N r rows=(misses (range N) r rows.toFinset).card-rows.toFinset.card := by
  have h := covers_add_misses (range N) r rows.toFinset
  simp only [card_range] at h
  simp only [exampleDeficit,Newton.fastChoose_correct,countRowCovers_correct]
  omega

/-- A finite check of all pairs of ground points excludes covers of size at most two,
including covers that use points outside the chosen ground. -/
theorem core_of_pair_tests {V : Finset α} {G : Family α} (room : 2≤V.card)
    (support : ∀ E ∈ G, E ⊆ V) (pairs : ∀ x ∈ V, ∀ y ∈ V, ∃ E ∈ G, x ∉ E ∧ y ∉ E) :
    CoverAtLeast G 3 := by
  intro D covers
  by_contra! small
  have cap := (card_le_card (inter_subset_left : D ∩ V ⊆ D)).trans (show D.card ≤ 2 by omega)
  obtain ⟨P,inc,sub,cnt⟩ := exists_subsuperset_card_eq (inter_subset_right : D ∩ V ⊆ V) cap room
  obtain ⟨x,y,_,ep⟩ := card_eq_two.mp cnt
  have vx : x ∈ V := sub (by simp [ep])
  have vy : y ∈ V := sub (by simp [ep])
  obtain ⟨E,hE,hx,hy⟩ := pairs x vx y vy
  obtain ⟨z,hD,he⟩ := covers _ hE
  have hit := inc (mem_inter.mpr ⟨hD,support _ hE he⟩)
  rw [ep,mem_insert,mem_singleton] at hit
  rcases hit with rfl|rfl <;> contradiction

end Tau4Covering
