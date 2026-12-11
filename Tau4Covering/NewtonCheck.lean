module

public import Tau4Covering.NewtonCertificate
import Mathlib.Tactic.Ring

/-! # Kernel-checkable integer evaluation of Newton certificates -/

@[expose] public section

namespace Tau4Covering.Newton
open Finset

/-- Generate a row of Pascal's triangle by exact successive multiplication
and division. The factorial or a full triangle is never constructed. -/
def chooseRun (n : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | left+1,j,c => c::chooseRun n left (j+1) (c*(n-j)/(j+1))

private theorem run_get (n len j i : ℕ) (h : i<len) :
    (chooseRun n len j (n.choose j))[i]?=some (n.choose (j+i)) := by
  induction len generalizing j i with
  | zero => omega
  | succ len ih =>
    have step := Nat.choose_succ_right_eq n j
    have eq : n.choose j*(n-j)/(j+1)=n.choose (j+1) := by rw [← step,Nat.mul_div_cancel _ (by omega)]
    cases i with
    | zero => simp [chooseRun]
    | succ i =>
      simp only [chooseRun,List.getElem?_cons_succ,eq]
      simpa only [show j+1+i=j+(i+1) by omega] using ih (j+1) i (by omega)

def chooseRow (n d : ℕ) : Array ℕ := (chooseRun n (d+1) 0 1).toArray

private theorem row_get (n d i : ℕ) (hi : i≤d) : (chooseRow n d)[i]?.getD 0 = n.choose i := by
  have h := run_get n (d+1) 0 i (by omega)
  simpa [chooseRow,Nat.choose_zero_right,Nat.zero_add] using congrArg (·.getD 0) h

structure Row where
  coefficient : ℤ
  degree : ℕ
  values : Array ℕ
  deriving Inhabited

def rowOf (a : ℕ) (t : Term) : Row := ⟨t.coefficient,t.degree,chooseRow (a+t.offset) t.degree⟩
def atDegree (i : ℕ) (t : Row) : ℤ :=
  if i≤t.degree then t.coefficient*(t.values[t.degree-i]?.getD 0 : ℕ) else 0

def rowValue (rows : List Row) (i : ℕ) : ℤ := (rows.map (atDegree i)).sum

private theorem rows_correct (p : Poly) (a i : ℕ) :
    rowValue (p.map (rowOf a)) i=difference p a i := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    change atDegree i (rowOf a t)+rowValue (ts.map (rowOf a)) i=(_+difference ts a i)
    rw [ih]
    unfold atDegree rowOf; dsimp only
    rw [row_get _ _ _ (Nat.sub_le ..)]

def checkSums (f : ℕ → ℤ) : ℕ → ℕ → ℤ → Bool
  | 0,_,_ => true
  | left+1,i,acc =>
    let s := acc+f i
    decide (0≤s) && checkSums f left (i+1) s

theorem checked_sums (f : ℕ → ℤ) (left i : ℕ) (acc : ℤ) (nonneg : 0≤acc)
    (ok : checkSums f left i acc=true) :
    ∀ j, j≤left → 0≤acc+∑ u ∈ range j, f (i+u) := by
  induction left generalizing i acc with
  | zero =>
    intro j h
    obtain rfl : j=0 := by omega
    simpa using nonneg
  | succ left ih =>
    change (decide (0≤acc+f i) && checkSums f left (i+1) (acc+f i))=true at ok
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro j hj
    cases j with
    | zero => simpa using nonneg
    | succ j =>
      have bound := ih (i+1) (acc+f i) (of_decide_eq_true h) rest j (by omega)
      rw [sum_range_succ']
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,add_assoc,add_comm,add_left_comm] using bound

/-- Execute all tests with cached Pascal rows. Use a single infinite cell
after the last finite interval. -/
def check (p : Poly) (d a : ℕ) (width : Option ℕ) : Bool :=
  let rows := p.map (rowOf a)
  p.all (fun t => decide (t.degree ≤ d)) &&
    match width with
    | none => (List.range (d+1)).all (fun i => decide (0≤rowValue rows i))
    | some h => let weights := chooseRow h d
                checkSums (fun i => rowValue rows i*(weights[i]?.getD 0 : ℕ)) (d+1) 0 0

theorem check_sound (p : Poly) (d a : ℕ) (width : Option ℕ) (ok : check p d a width=true) :
    ∀ x, a≤x → (∀ h, width=some h → x≤a+h) → 0≤eval p x := by
  unfold check at ok
  obtain ⟨rank,checked⟩ := Bool.and_eq_true_iff.mp ok
  have top (t) (ht : t ∈ p) : t.degree≤d := of_decide_eq_true (List.all_eq_true.mp rank t ht)
  intro x lo bound
  cases width with
  | none =>
    apply tail_positive p d a top _ x lo
    intro i hi
    have hh := of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr (by omega)))
    rwa [rows_correct] at hh
  | some h =>
    apply finite_positive p d a h top _ x lo (bound h rfl)
    intro j hj
    have c := checked_sums _ _ _ _ (by decide : (0:ℤ)≤0) checked j hj
    simp only [zero_add] at c
    change 0 ≤ ∑ i ∈ range j, difference p a i*(h.choose i : ℤ)
    convert c using 1
    apply sum_congr rfl
    intro i hi
    simp only [rows_correct,row_get _ _ _ (show i≤d by have := mem_range.mp hi; omega)]

end Tau4Covering.Newton
