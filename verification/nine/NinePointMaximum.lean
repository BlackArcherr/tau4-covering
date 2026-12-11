import Nine3Proof0012
import Nine3Bridge
import Nine4Proof0023
import Nine4Bridge

namespace Tau4Covering
open Nine
/-- The optimum for intersecting four-sets on nine points with covering number at least four. -/
theorem nine_four_exact : ∃ F : Family (Fin 9), FourAdmissible 9 F ∧ F.card=41 ∧
    ∀ G, FourAdmissible 9 G → G.card≤41 := by
  refine ⟨nineFamily,nine_four_attained.1,nine_four_attained.2,?_⟩
  intro F h
  by_contra! big
  obtain ⟨p,hp,G,ok,size,petals,out,cap⟩ := normalize F h (by omega)
  rcases hp with rfl|rfl
  · have sat := raw_satisfied (Or.inl rfl) G ok size petals out cap
    exact Nine3.impossible _ (Nine3.satisfiesTable G sat)
  · have sat := raw_satisfied (Or.inr rfl) G ok size petals out cap
    exact Nine4.impossible _ (Nine4.satisfiesTable G sat)

#print axioms nine_four_exact
end Tau4Covering
