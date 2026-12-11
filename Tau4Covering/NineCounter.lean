module

public import Tau4Covering.NineNormalForm
public import Std.Sat.CNF.Dimacs
public import Std.Tactic.BVDecide.LRAT.Checker
public import Mathlib.Data.List.Sublists

/-! # A sound unary cardinality encoding for the nine-point SAT certificate -/

@[expose] public section

namespace Tau4Covering.Nine
open Finset
open Std.Sat

/-- A variable means that a given list contains at least a stated number of selected edges. -/
abbrev Key := List Edge × ℕ
abbrev Lit := Key × Bool
abbrev Clause := List Lit
abbrev Formula := List Clause

def value (F : Family Point) (v : Key) : Bool := decide (v.2 ≤ v.1.countP (fun A => decide (A ∈ F)))
def valid (F : Family Point) (c : Clause) : Prop := ∃ lit ∈ c, value F lit.1=lit.2
def unit (A : Edge) (pos : Bool) : Lit := (([A],1),pos)

@[simp] theorem value_one (F : Family Point) (A : Edge) : value F ([A],1)=decide (A ∈ F) := by
  by_cases h : A ∈ F <;> simp [value,h]

/-- If the sum of the two counts exceeds i+j then at least one summand
exceeds its own threshold. Out-of-range alternatives can be dropped. -/
def counterClause (L R : List Edge) (i j : ℕ) : Clause :=
  [((L++R,i+j+1),false)] ++ (if i<L.length then [((L,i+1),true)] else []) ++
    (if j<R.length then [((R,j+1),true)] else [])

theorem counter_valid (F : Family Point) (L R : List Edge) (i j : ℕ) : valid F (counterClause L R i j) := by
  let pred (A : Edge) := decide (A ∈ F)
  by_cases a : i<L.countP pred
  · have l := a.trans_le (List.countP_le_length ..)
    exact ⟨((L,i+1),true),by simp [counterClause,l],by simpa [value,pred] using a⟩
  by_cases b : j<R.countP pred
  · have r := b.trans_le (List.countP_le_length ..)
    exact ⟨((R,j+1),true),by simp [counterClause,r],by simpa [value,pred] using b⟩
  refine ⟨((L++R,i+j+1),false),by simp [counterClause],?_⟩
  change decide (i+j+1≤(L++R).countP pred)=false
  simp only [decide_eq_false_iff_not,List.countP_append]; omega

/-- Upper-counter clauses on a balanced tree. Bounds equal to the threshold
need no further successors. A leaf has the same variable as its ground edge. -/
def counter : ℕ → ℕ → List Edge → Formula
  | 0,_,_ => []
  | fuel+1,target,ls =>
    if ls.length≤1 then [] else
    let L := ls.take (ls.length/2)
    let R := ls.drop (ls.length/2)
    (counter fuel target L) ++ (counter fuel target R) ++
      (List.range (min target L.length+1)).flatMap (fun i =>
        ((List.range (min target R.length+1)).filter (fun j => i+j<target)).map (fun j => counterClause L R i j))

theorem counter_sound (F : Family Point) (fuel target : ℕ) (rows : List Edge) :
    ∀ c ∈ counter fuel target rows, valid F c := by
  induction fuel generalizing rows with
  | zero => simp [counter]
  | succ f ih =>
    intro c hc
    simp only [counter] at hc
    split at hc
    · simp at hc
    · simp only [List.mem_append,List.mem_flatMap,List.mem_map] at hc
      rcases hc with (h|h)|⟨i,_,j,_,rfl⟩
      · exact ih _ _ h
      · exact ih _ _ h
      · exact counter_valid F _ _ i j

/-- Repeated keys deliberately share one DIMACS variable. Every key in the
formula receives the value of its first occurrence in this list. -/
def keys (f : Formula) : List Key := (f.flatMap (fun c => c.map Prod.fst)).eraseDups

def encode (f : Formula) : CNF ℕ :=
  let names := keys f
  ⟨(f.map (fun c => CNF.Clause.ofLiterals (c.map (fun l => (names.idxOf l.1,l.2))))).toArray⟩

private theorem read_index (ls : List Key) (x : Key) (hx : x ∈ ls) :
    ls[ls.idxOf x]?.getD ([],0)=x := by
  simp [List.getElem?_idxOf hx]

theorem encoded_satisfiable (F : Family Point) (f : Formula) (sat : ∀ c ∈ f, valid F c) :
    ¬(encode f).Unsat := by
  let names := keys f
  let assign (i : ℕ) := value F (names[i]?.getD ([],0))
  intro impossible
  have h := impossible assign
  have good : (encode f).eval assign=true := by
    change ((f.map _).toArray.all (CNF.Clause.eval assign))=true
    rw [Array.all_eq_true_iff_forall_mem]; intro c hc
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (by simpa using hc)
    obtain ⟨lit,hl,ev⟩ := sat _ hr
    have mem : lit.1 ∈ names := List.mem_eraseDups.mpr
      (List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨lit,hl,rfl⟩⟩)
    apply (CNF.Clause.sat_def assign _).mp
    apply CNF.Clause.sat_iff_exists_mem_eq.mpr
    refine ⟨((keys f).idxOf lit.1,lit.2),?_,?_⟩
    · change _ ∈ (CNF.Clause.ofLiterals _).literals
      rw [CNF.Clause.literals_ofLiterals]; exact List.mem_map.mpr ⟨lit,hl,rfl⟩
    · change value F (names[names.idxOf lit.1]?.getD ([],0))=lit.2
      rw [read_index _ _ mem]; exact ev
  rw [good] at h; contradiction

end Tau4Covering.Nine
