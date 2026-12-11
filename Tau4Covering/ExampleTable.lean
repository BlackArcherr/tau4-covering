module

public import Tau4Covering.ExampleCounts

@[expose] public section

/-! # The ten ground sizes in the numerical table of Appendix Д.3

Each concrete core has rank 20 and covering number three. Its computed
avoidance deficit is exact. The family represented by each row of the table
has a centre outside the listed ground of size n−1. -/

namespace Tau4Covering.ExampleTable
open Finset
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- six edges with no close pairs on the ground of size 40. -/
def rows41 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,24,25,26,27,28,29,30,31},
   {0,1,2,3,12,13,14,15,16,17,18,19,24,25,26,27,32,33,34,35},
   {4,5,6,7,12,13,14,15,20,21,22,23,24,25,26,27,36,37,38,39},
   {0,1,2,3,8,9,10,11,20,21,22,23,32,33,34,35,36,37,38,39},
   {4,5,6,7,16,17,18,19,20,21,22,23,28,29,30,31,32,33,34,35},
   {8,9,10,11,12,13,14,15,16,17,18,19,28,29,30,31,36,37,38,39}]

theorem example_41 :
    let G := rows41.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,4,8} : Finset ℕ) ∧
    (misses (range 40) 19 G).card-G.card=114 := by
  let G := rows41.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 40 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 40, ∀ y ∈ range 40, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,4,8} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 40 19 rows41).symm.trans (by decide +kernel)

/-- three pairs (6,6,7) on the ground of size 41. -/
def rows42 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,20,21,22,23,24,25},
   {14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33},
   {14,15,16,17,18,19,20,21,22,23,24,25,26,27,34,35,36,37,38,39},
   {0,1,2,3,4,5,6,28,29,30,31,32,33,34,35,36,37,38,39,40},
   {7,8,9,10,11,12,13,28,29,30,31,32,33,34,35,36,37,38,39,40}]

theorem example_42 :
    let G := rows42.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,7,14} : Finset ℕ) ∧
    (misses (range 41) 19 G).card-G.card=1254 := by
  let G := rows42.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 41 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 41, ∀ y ∈ range 41, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,7,14} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 41 19 rows42).symm.trans (by decide +kernel)

/-- three pairs (4,6,8) on the ground of size 42. -/
def rows43 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,23},
   {16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35},
   {16,17,18,19,20,21,22,23,24,25,26,27,28,29,36,37,38,39,40,41},
   {0,1,2,3,4,5,6,7,30,31,32,33,34,35,36,37,38,39,40,41},
   {8,9,10,11,12,13,14,15,30,31,32,33,34,35,36,37,38,39,40,41}]

theorem example_43 :
    let G := rows43.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,8,16} : Finset ℕ) ∧
    (misses (range 42) 19 G).card-G.card=9234 := by
  let G := rows43.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 42 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 42, ∀ y ∈ range 42, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,8,16} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 42 19 rows43).symm.trans (by decide +kernel)

/-- three pairs (3,6,8) on the ground of size 43. -/
def rows44 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21,22},
   {17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36},
   {17,18,19,20,21,22,23,24,25,26,27,28,29,30,37,38,39,40,41,42},
   {0,1,2,3,4,5,6,7,31,32,33,34,35,36,37,38,39,40,41,42},
   {8,9,10,11,12,13,14,15,31,32,33,34,35,36,37,38,39,40,41,42}]

theorem example_44 :
    let G := rows44.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,8,17} : Finset ℕ) ∧
    (misses (range 43) 19 G).card-G.card=53104 := by
  let G := rows44.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 43 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 43, ∀ y ∈ range 43, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,8,17} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 43 19 rows44).symm.trans (by decide +kernel)

/-- three pairs (1,5,9) on the ground of size 45. -/
def rows46 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,39,40,41,42,43},
   {0,1,2,3,4,5,6,7,8,34,35,36,37,38,39,40,41,42,43,44},
   {9,10,11,12,13,14,15,16,17,34,35,36,37,38,39,40,41,42,43,44}]

theorem example_46 :
    let G := rows46.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,9,19} : Finset ℕ) ∧
    (misses (range 45) 19 G).card-G.card=1020070 := by
  let G := rows46.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 45 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 45, ∀ y ∈ range 45, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,9,19} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 45 19 rows46).symm.trans (by decide +kernel)

/-- three pairs (1,1,9) on the ground of size 49. -/
def rows50 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39},
   {0,1,2,3,4,5,6,7,8,38,39,40,41,42,43,44,45,46,47,48},
   {9,10,11,12,13,14,15,16,17,38,39,40,41,42,43,44,45,46,47,48}]

theorem example_50 :
    let G := rows50.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,9,19} : Finset ℕ) ∧
    (misses (range 49) 19 G).card-G.card=106366234 := by
  let G := rows50.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 49 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 49, ∀ y ∈ range 49, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,9,19} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 49 19 rows50).symm.trans (by decide +kernel)

/-- K5(9,9,9) on the ground of size 50. -/
def rows51 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21,22},
   {17,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40},
   {18,21,23,24,25,26,27,28,29,30,31,41,42,43,44,45,46,47,48,49},
   {19,22,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49}]

theorem example_51 :
    let G := rows51.toFinset
    G.card=5 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,17,41} : Finset ℕ) ∧
    (misses (range 50) 19 G).card-G.card=270916417 := by
  let G := rows51.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 50 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 50, ∀ y ∈ range 50, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,17,41} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 50 19 rows51).symm.trans (by decide +kernel)

/-- K5(14,4,4) on the ground of size 55. -/
def rows56 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20,21,22},
   {17,20,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40},
   {18,21,23,24,25,26,27,28,29,30,31,32,33,34,35,36,41,42,43,44},
   {19,22,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54}]

theorem example_56 :
    let G := rows56.toFinset
    G.card=5 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,17,41} : Finset ℕ) ∧
    (misses (range 55) 19 G).card-G.card=19932241133 := by
  let G := rows56.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 55 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 55, ∀ y ∈ range 55, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,17,41} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 55 19 rows56).symm.trans (by decide +kernel)

/-- three pairs (1,1,2) on the ground of size 56. -/
def rows57 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39},
   {0,1,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55},
   {2,3,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55}]

theorem example_57 :
    let G := rows57.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,2,19} : Finset ℕ) ∧
    (misses (range 56) 19 G).card-G.card=41609154174 := by
  let G := rows57.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 56 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 56, ∀ y ∈ range 56, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,2,19} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 56 19 rows57).symm.trans (by decide +kernel)

/-- three pairs (1,1,1) on the ground of size 57. -/
def rows58 : List (Finset ℕ) :=
  [{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19},
   {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38},
   {19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39},
   {0,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56},
   {1,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56}]

theorem example_58 :
    let G := rows58.toFinset
    G.card=6 ∧ (G : Set (Finset ℕ)).Sized 20 ∧ (G : Set (Finset ℕ)).Intersecting ∧
    CoverAtLeast G 3 ∧ Covers G ({0,1,19} : Finset ℕ) ∧
    (misses (range 57) 19 G).card-G.card=80243301594 := by
  let G := rows58.toFinset
  change G.card=_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have small : ∀ E ∈ G, E ⊆ range 57 := by decide +kernel
  have rank : ∀ E ∈ G, E.card=20 := by decide +kernel
  have meets : ∀ A ∈ G, ∀ B ∈ G, ¬Disjoint A B := by decide +kernel
  have miss : ∀ x ∈ range 57, ∀ y ∈ range 57, ∃ E ∈ G, x ∉ E ∧ y ∉ E := by decide +kernel
  have witness : ∀ E ∈ G, ∃ a ∈ ({0,1,19} : Finset ℕ), a ∈ E := by decide +kernel
  refine ⟨by decide +kernel, rank, (fun _ ha _ hb => meets _ ha _ hb),
    core_of_pair_tests (by decide) small miss, witness, ?_⟩
  exact (exampleDeficit_correct 57 19 rows58).symm.trans (by decide +kernel)

end Tau4Covering.ExampleTable
