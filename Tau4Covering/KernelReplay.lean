module

public import Tau4Covering.WindowData

/-! # Independently checkable units for the kernel replay -/

@[expose] public section

namespace Tau4Covering.WindowPoly
open Newton

def Each (f : Poly → Bool) : List Poly → Prop
  | [] => True
  | p::ps => f p=true ∧ Each f ps

private theorem all_of_each (f : Poly → Bool) (ps : List Poly) (h : Each f ps) : ps.all f=true := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact Bool.and_eq_true_iff.mpr ⟨h.1,ih h.2⟩

theorem cell_of_each (k : ℕ) (c : Cell) (valid : (decide (3*k≤c.start) && validCut k c)=true)
    (h : Each (fun p => checkPolynomial p (k-1) (c.start-3*k) c.width) (checks k c.mask c.cut)) :
    checkCell k c=true := Bool.and_eq_true_iff.mpr ⟨valid,all_of_each _ _ h⟩

def CertifiedRange (start : ℕ) : ℕ → Prop
  | 0 => True
  | count+1 => checkChain start (47*start/10-start) (cellsFor start)=true ∧ CertifiedRange (start+1) count

theorem certified_member {start count k : ℕ} (h : CertifiedRange start count) (lo : start≤k) (hi : k<start+count) :
    checkChain k (47*k/10-k) (cellsFor k)=true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    by_cases e : k=start
    · exact e ▸ h.1
    · exact ih h.2 (by omega) (by omega)

end Tau4Covering.WindowPoly
