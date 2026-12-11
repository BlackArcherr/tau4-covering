module

public import Tau4Covering.NewtonStream
import Mathlib.Tactic.Ring

/-! # Collect like binomial terms before evaluating a certificate -/

@[expose] public section

namespace Tau4Covering.Newton

def addTerm (t : Term) : Poly → Poly
  | [] => if t.coefficient=0 then [] else [t]
  | u::p =>
    if t.offset=u.offset ∧ t.degree=u.degree then
      if t.coefficient+u.coefficient=0 then p else {u with coefficient := t.coefficient+u.coefficient}::p
    else u::addTerm t p

def collect : Poly → Poly
  | [] => []
  | t::p => addTerm t (collect p)

private theorem addTerm_correct (t : Term) (p : Poly) (x : ℕ) :
    eval (addTerm t p) x=t.coefficient*((x+t.offset).choose t.degree : ℤ)+eval p x := by
  induction p with
  | nil => by_cases h : t.coefficient=0 <;> simp [addTerm,h,eval]
  | cons u p ih =>
    rw [addTerm]
    by_cases h : t.offset=u.offset ∧ t.degree=u.degree
    · simp only [h.1,h.2,and_self,eq_self,ite_true]
      by_cases zero : t.coefficient+u.coefficient=0
      · simp only [zero,ite_true]; change _ = _ + (u.coefficient*_+eval p x)
        have eq := congrArg (· *((x+u.offset).choose u.degree : ℤ)) zero
        simp only [add_mul,zero_mul] at eq; omega
      · simp only [zero,ite_false]; simp [eval]; ring
    · simp only [h,ite_false]
      change _+eval (addTerm t p) x=_+(_+eval p x); rw [ih]; ring

theorem collect_correct (p : Poly) (x : ℕ) : eval (collect p) x=eval p x := by
  induction p with
  | nil => rfl
  | cons t p ih => rw [collect,addTerm_correct,ih]; rfl

def checkPolynomial (p : Poly) (d a : ℕ) (width : Option ℕ) :=
  binomialCheck (collect p) d a width

theorem checkPolynomial_sound (p : Poly) (d a : ℕ) (width : Option ℕ) (ok : checkPolynomial p d a width=true) :
    ∀ x, a≤x → (∀ h, width=some h → x≤a+h) → 0≤eval p x := by
  intro x lo hi
  have good := binomialCheck_sound _ d a width ok x lo hi
  rwa [collect_correct] at good

end Tau4Covering.Newton
