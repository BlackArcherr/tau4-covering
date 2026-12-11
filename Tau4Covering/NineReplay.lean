module

public import Tau4Covering.NineFormula
public import Std.Tactic.BVDecide.LRAT.Parser

/-! # The nine-point extremum from two independently checkable LRAT certificates -/

@[expose] public section

namespace Tau4Covering.Nine
open Std.Tactic.BVDecide

def checkBytes (p : ℕ) (data : ByteArray) : Bool :=
  match LRAT.parseLRATProof data with
  | .error _ => false
  | .ok proof => LRAT.check proof (encode (raw p))

theorem unsat_of_certificate (p : ℕ) (data : ByteArray) (h : checkBytes p data=true) : (encode (raw p)).Unsat := by
  unfold checkBytes at h
  split at h
  · contradiction
  · exact LRAT.check_sound _ _ h

theorem nine_four_exact_from_certificates (a b : ByteArray) (ha : checkBytes 3 a=true) (hb : checkBytes 4 b=true) :
    ∃ F : Family Point, FourAdmissible 9 F ∧ F.card=41 ∧ ∀ G, FourAdmissible 9 G → G.card≤41 :=
  ⟨nineFamily,nine_four_attained.1,nine_four_attained.2,nine_upper_of_refutations
    (unsat_of_certificate 3 a ha) (unsat_of_certificate 4 b hb)⟩

end Tau4Covering.Nine
