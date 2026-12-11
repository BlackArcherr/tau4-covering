module

public import Tau4Covering.NineCounter

/-! # Kernel-checkable binary-resolution chains with packed clauses

Each bit position represents a variable. The two naturals represent positive and
negative literals. Only the arithmetic check on a single chain is reduced at a
time; its preceding clauses are available as ordinary proved declarations. -/

@[expose] public section

namespace Tau4Covering.Resolution

structure Bits where
  pos : ℕ
  neg : ℕ
  deriving Inhabited, DecidableEq

def Holds (a : ℕ → Bool) (c : Bits) : Prop :=
  (∃ i, c.pos.testBit i=true ∧ a i=true) ∨ ∃ i, c.neg.testBit i=true ∧ a i=false

def below (c d : Bits) : Bool := c.pos &&& d.pos == c.pos && (c.neg &&& d.neg == c.neg)

private theorem subset_bit {u v : ℕ} (h : u &&& v=u) {i : ℕ} (mem : u.testBit i=true) : v.testBit i=true := by
  have hh := congrArg (·.testBit i) h
  simpa [Nat.testBit_and,mem] using hh

theorem weaken {c d : Bits} (sub : below c d=true) {a} (h : Holds a c) : Holds a d := by
  obtain ⟨pos,neg⟩ := Bool.and_eq_true_iff.mp sub
  rcases h with ⟨i,mem,v⟩|⟨i,mem,v⟩
  · exact Or.inl ⟨i,subset_bit (beq_iff_eq.mp pos) mem,v⟩
  · exact Or.inr ⟨i,subset_bit (beq_iff_eq.mp neg) mem,v⟩

def clear (mask i : ℕ) := mask ^^^ (mask &&& 2^i)

private theorem clear_other {i j : ℕ} (ne : i≠j) (m : ℕ) : (clear m i).testBit j=m.testBit j := by
  simp [clear,ne]

def cut (c d : Bits) (v : ℕ) : Bits :=
  ⟨clear c.pos v ||| d.pos,c.neg ||| clear d.neg v⟩

theorem cut_sound {c d : Bits} {a : ℕ → Bool} (hc : Holds a c) (hd : Holds a d) (v : ℕ) : Holds a (cut c d v) := by
  cases b : a v with
  | false =>
    rcases hc with ⟨i,h,yes⟩|⟨i,h,no⟩
    · have ne : v≠i := by rintro rfl; rw [yes] at b; contradiction
      exact Or.inl ⟨i,by simp [cut,Nat.testBit_or,clear_other ne,h],yes⟩
    · exact Or.inr ⟨i,by simp [cut,Nat.testBit_or,h],no⟩
  | true =>
    rcases hd with ⟨i,h,yes⟩|⟨i,h,no⟩
    · exact Or.inl ⟨i,by simp [cut,Nat.testBit_or,h],yes⟩
    · have ne : v≠i := by rintro rfl; rw [no] at b; contradiction
      exact Or.inr ⟨i,by simp [cut,Nat.testBit_or,clear_other ne,h],no⟩

def Entails (prem : (ℕ → Bool) → Prop) (c : Bits) := ∀ a, prem a → Holds a c

structure Fact (prem : (ℕ → Bool) → Prop) where
  bits : Bits
  proof : Entails prem bits

structure Op (prem : (ℕ → Bool) → Prop) where
  tag : ℕ
  fact : Fact prem

def fact {prem c} (h : Entails prem c) : Fact prem := ⟨c,h⟩
def op {prem c} (tag : ℕ) (h : Entails prem c) : Op prem := ⟨tag,fact h⟩

def next {prem} (c : Bits) (s : Op prem) : Bits :=
  if s.tag%2=0 then cut c s.fact.bits (s.tag/2) else cut s.fact.bits c (s.tag/2)

def run {prem} (c : Bits) (ops : List (Op prem)) := ops.foldl next c

private theorem run_sound {prem c} (hc : Entails prem c) (ops : List (Op prem)) : Entails prem (run c ops) := by
  induction ops generalizing c with
  | nil => exact hc
  | cons s ss ih =>
    apply ih
    intro a h; simp only [next]; split
    · exact cut_sound (hc a h) (s.fact.proof a h) _
    · exact cut_sound (s.fact.proof a h) (hc a h) _

theorem chain {prem c d} (start : Entails prem c) (ops : List (Op prem))
    (ok : below (run c ops) d=true) : Entails prem d :=
  fun a h => weaken ok (run_sound start ops a h)

def getBits (t : Array (Array Bits)) (i : ℕ) := t[i/64]![i%64]!
def Prem (table : Array (Array Bits)) (n : ℕ) (a : ℕ → Bool) := ∀ i, i<n → Holds a (getBits table i)

theorem input {t n i c} (valid : i<n) (eq : getBits t i=c) : Entails (Prem t n) c :=
  fun _ h => eq ▸ h i valid

theorem false_of_empty {prem} (empty : Entails prem ⟨0,0⟩) (a : ℕ → Bool) (h : prem a) : False := by
  have z := empty a h
  simp [Holds] at z

end Tau4Covering.Resolution
