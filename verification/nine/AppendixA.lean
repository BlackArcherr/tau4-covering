import NinePointMaximum
import Tau4Covering.Article

namespace Tau4Covering.Article

/-- Proposition A.1, with the same extremal function as Theorem 1.1. -/
theorem appendix_a : c 7 4 4 = 35 ∧ c 8 4 4 = 35 ∧ c 9 4 4 = 41 :=
  ⟨(four_maximum seven_four_exact).1, (four_maximum eight_four_exact).1,
   (four_maximum nine_four_exact).1⟩

#print axioms appendix_a
end Tau4Covering.Article
