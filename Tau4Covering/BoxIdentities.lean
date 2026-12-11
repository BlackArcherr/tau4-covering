module

public import Tau4Covering.BoxPolynomial
public import Mathlib.Data.List.Sublists

/-! # The finite sums in Section 2 -/

@[expose] public section
namespace Tau4Covering
open Finset

/-- Each position is an independent choice even for lists with repeated widths. -/
theorem box_inclusion_exclusion (v r : ℕ) (ms : List ℕ) (room : ms.sum≤v) :
    (boxCount v r ms : ℤ) =
      (ms.sublists'.map fun ws => (-1:ℤ)^ws.length * (v-ws.sum).choose r).sum := by
  induction ms generalizing v with
  | nil => simp
  | cons b ms ih =>
    rw [List.sum_cons] at room
    have e : (boxCount v r (b::ms):ℤ) + boxCount (v-b) r ms = boxCount v r ms := by
      exact_mod_cast box_exclusion v r b ms room
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
    have neg (ws : List ℕ) :
        (-1:ℤ)^(b::ws).length * ((v-(b::ws).sum).choose r : ℤ) =
          -((-1:ℤ)^ws.length * ((v-b-ws.sum).choose r : ℤ)) := by
      simp [pow_succ,Nat.sub_sub]
    simp only [Function.comp_def,neg]
    have h := ih (v-b) (by omega)
    have d := congrArg Neg.neg h
    rw [List.sum_neg,List.map_map] at d
    simp only [Function.comp_def] at d
    rw [← d, ← ih v (by omega)]
    omega

theorem box_first_after (v r a x : ℕ) (ms : List ℕ) :
    boxCount (v-a) (r+1) ((x-a)::ms) =
      ∑ j ∈ range (x-a), boxCount (v-(a+j+1)) r ms := by
  rw [box_succ]
  apply sum_congr rfl
  intro j _
  rw [Nat.sub_sub,Nat.add_assoc]

theorem box_pascal (v r : ℕ) (ms : List ℕ) (room : ms.sum≤v) :
    boxCount (v+1) (r+1) ms = boxCount v (r+1) ms + boxCount v r ms := by
  induction ms generalizing v with
  | nil => simp only [box_nil]; exact (Nat.choose_succ_succ v r).trans (Nat.add_comm ..)
  | cons b ms ih =>
    rw [List.sum_cons] at room
    have a := box_exclusion (v+1) (r+1) b ms (by omega)
    rw [show v+1-b=v-b+1 by omega,ih _ (by omega),ih _ (by omega)] at a
    have e := box_exclusion v (r+1) b ms room
    have f := box_exclusion v r b ms room
    omega

end Tau4Covering
