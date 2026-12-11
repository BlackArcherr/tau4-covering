module

public import Tau4Covering.NineFormula
public import Tau4Covering.Resolution

/-! # Connect concrete packed input clauses to the combinatorial model -/

@[expose] public section

namespace Tau4Covering.Resolution
open Nine
open Finset

abbrev NLit := ℕ × Bool
abbrev InputRows := List (List NLit)

def pack : List NLit → Bits
  | [] => ⟨0,0⟩
  | (v,pol)::ls =>
    let c := pack ls
    if pol then ⟨c.pos ||| 2^v,c.neg⟩ else ⟨c.pos,c.neg ||| 2^v⟩

theorem packed_valid {a : ℕ → Bool} (ls : List NLit) (ok : ∃ l ∈ ls, a l.1=l.2) : Holds a (pack ls) := by
  induction ls with
  | nil => simp at ok
  | cons l ls ih =>
    obtain ⟨⟨j,b⟩,hl,v⟩ := ok
    obtain ⟨i,p⟩ := l
    rcases List.mem_cons.mp hl with e|e
    · cases e
      cases b
      · exact Or.inr ⟨j,by simp [pack],v⟩
      · exact Or.inl ⟨j,by simp [pack],v⟩
    · have h := ih ⟨(j,b),e,v⟩
      rcases h with ⟨k,yes,hk⟩|⟨k,no,hk⟩
      · exact Or.inl ⟨k,by cases p <;> simp [pack,yes],hk⟩
      · exact Or.inr ⟨k,by cases p <;> simp [pack,no],hk⟩

def rowMatches (names : ℕ → Key) (r : Nine.Clause) (ls : List NLit) : Bool :=
  (ls.map (fun l => (names l.1,l.2))) == r

def checkBlock (names : ℕ → Key) (table : Array (Array Bits)) : ℕ → Nine.Formula → InputRows → Bool
  | _,[],[] => true
  | j,c::cs,l::ls => rowMatches names c l && decide (pack l=getBits table j) && checkBlock names table (j+1) cs ls
  | _,_,_ => false

theorem checkBlock_sound (names : ℕ → Key) (table : Array (Array Bits)) (F : Family Point)
    (start : ℕ) (rows : Nine.Formula) (inputs : InputRows)
    (checked : checkBlock names table start rows inputs=true) (sat : ∀ c ∈ rows,valid F c) :
    ∀ j, start≤j → j<start+rows.length → Holds (fun i => value F (names i)) (getBits table j) := by
  induction rows generalizing start inputs with
  | nil => intro j lo hi; simp only [List.length_nil,Nat.add_zero] at hi; omega
  | cons c cs ih =>
    cases inputs with
    | nil => simp [checkBlock] at checked
    | cons l ls =>
      obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨matched,packed⟩ := Bool.and_eq_true_iff.mp h
      intro j low high
      by_cases eq : j=start
      · subst j
        rw [← of_decide_eq_true packed]
        apply packed_valid
        obtain ⟨lit,ml,yes⟩ := sat c List.mem_cons_self
        have v := beq_iff_eq.mp matched
        change l.map (fun t => (names t.1,t.2))=c at v
        rw [← v] at ml
        obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ml
        exact ⟨t,mt,yes⟩
      · exact ih (start+1) ls rest (fun d hd => sat d (List.mem_cons_of_mem _ hd)) j (by omega)
          (by simp only [List.length_cons] at high; omega)

def localCheck (p start width : ℕ) (names : ℕ → Key) (table : Array (Array Bits)) (rows : InputRows) :=
  checkBlock names table start (((raw p).drop start).take width) rows

theorem local_sound {p start width : ℕ} (names : ℕ → Key) (table : Array (Array Bits)) (rows : InputRows)
    (room : start+width≤(raw p).length) (checked : localCheck p start width names table rows=true)
    (F : Family Point) (sat : ∀ c ∈ raw p, valid F c) {j : ℕ} (lo : start≤j) (hi : j<start+width) :
    Holds (fun i => value F (names i)) (getBits table j) := by
  apply checkBlock_sound names table F start _ rows checked (fun c h => sat c (List.mem_of_mem_drop (List.mem_of_mem_take h))) j lo
  simp only [List.length_take,List.length_drop]; omega

end Tau4Covering.Resolution
