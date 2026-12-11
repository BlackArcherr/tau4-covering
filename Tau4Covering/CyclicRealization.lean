module

public import Tau4Covering.CyclicCounts
import Mathlib.Order.Interval.Finset.Nat

/-! # Realization of every feasible triple of distances in Appendix Д.3 -/

@[expose] public section

namespace Tau4Covering.CyclicPairs
open Finset

private def intervalPart (a len d : ℕ) (pos : 0<d) (cap : 2*d≤len) : Part ℕ where
  pts := Ico a (a+len)
  left := Ico a (a+d)
  right := Ico (a+d) (a+2*d)
  lsub := by intro i h; simp only [mem_Ico] at *; omega
  rsub := by intro i h; simp only [mem_Ico] at *; omega
  separate := disjoint_left.mpr (by intro i h j; simp only [mem_Ico] at *; omega)
  ln := ⟨a,by simp [pos]⟩
  rn := ⟨a+d,by simp only [mem_Ico]; omega⟩

private theorem interval_size (a len d : ℕ) (p : 0<d) (cap : 2*d≤len) : PetalSize (intervalPart a len d p cap) d :=
  ⟨by simp [intervalPart],by simp [intervalPart]; omega⟩

/-- All feasible parameters give a six-edge uniform intersecting core of
covering number three using exactly the stated number of ground points. -/
theorem realize {k d₁ d₂ d₃ : ℕ} (a : 0<d₁) (b : 0<d₂) (c : 0<d₃)
    (ab : 2*d₁+d₂≤k) (bc : 2*d₂+d₃≤k) (ca : 2*d₃+d₁≤k) :
    ∃ G : Family ℕ, G.card=6 ∧ (G : Set (Finset ℕ)).Sized k ∧ (G : Set (Finset ℕ)).Intersecting ∧
      CoverAtLeast G 3 ∧ (∃ D, D.card=3 ∧ Covers G D) ∧ (G.biUnion id).card=3*k-d₁-d₂-d₃ ∧
      (∀ N, 3*k-d₁-d₂-d₃≤N → 2*(N+1)<5*k+1 →
        (misses (range N) (k-1) G).card+(N-k-d₁).choose (k-1)+(N-k-d₂).choose (k-1)+
          (N-k-d₃).choose (k-1)=6*(N-k).choose (k-1)) := by
  let u := k-d₁; let v := k-d₂; let w := k-d₃
  have x : 2*d₃≤u := by dsimp [u]; omega
  have y : 2*d₁≤v := by dsimp [v]; omega
  have z : 2*d₂≤w := by dsimp [w]; omega
  let X := intervalPart 0 u d₃ c x; let Y := intervalPart u v d₁ a y; let Z := intervalPart (u+v) w d₂ b z
  have xy : Disjoint X.pts Y.pts := disjoint_left.mpr (by intro i h j; simp only [X,Y,intervalPart,mem_Ico] at *; omega)
  have yz : Disjoint Y.pts Z.pts := disjoint_left.mpr (by intro i h j; simp only [Y,Z,intervalPart,mem_Ico] at *; omega)
  have zx : Disjoint Z.pts X.pts := disjoint_left.mpr (by intro i h j; simp only [Z,X,intervalPart,mem_Ico] at *; omega)
  have sx : X.pts.card+d₁=k := by simp [X,intervalPart,u]; omega
  have sy : Y.pts.card+d₂=k := by simp [Y,intervalPart,v]; omega
  have sz : Z.pts.card+d₃=k := by simp [Z,intervalPart,w]; omega
  have ix := interval_size 0 u d₃ c x; have iy := interval_size u v d₁ a y; have iz := interval_size (u+v) w d₂ b z
  obtain ⟨six,inter,lower,upper⟩ := admissible X Y Z xy yz zx
  obtain ⟨rank,_,supp⟩ := uniform_support X Y Z xy yz zx iy iz ix sx sy sz
  refine ⟨core X Y Z,six,rank,inter,lower,upper,by omega,?_⟩
  intro N room small
  have endPt : u+v+w ≤ N := by dsimp [u,v,w]; omega
  have vx : X.pts ⊆ range N := by intro i h; simp only [X,intervalPart,mem_Ico,mem_range] at *; omega
  have vy : Y.pts ⊆ range N := by intro i h; simp only [Y,intervalPart,mem_Ico,mem_range] at *; omega
  have vz : Z.pts ⊆ range N := by intro i h; simp only [Z,intervalPart,mem_Ico,mem_range] at *; omega
  simpa only [card_range] using exact_deficit X Y Z xy yz zx vx vy vz iy iz ix sx sy sz (by simpa using small)

end Tau4Covering.CyclicPairs
