module

public import Tau4Covering.ClusterAccuracy
public import Tau4Covering.SmallRankCore
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact certificates on 59 intervals of the deletion probability

The intervals are [j/250,(j+1)/250] for 67≤j≤125. Each entry gives the
critical-core size cutoff and the cluster distance. All comparisons are
decided by the kernel on rational numbers. -/

@[expose] public section

namespace Tau4Covering

private def linearCuts : Array (ℕ × ℕ) := #[
  (54,35), (53,35), (51,34), (50,33), (49,32), (48,31), (47,30), (46,30),
  (44,29), (43,28), (42,27), (42,27), (41,26), (40,26), (39,25), (38,24),
  (37,24), (37,23), (36,23), (35,22), (34,22), (34,21), (33,21), (32,20),
  (32,20), (31,19), (31,19), (30,19), (30,18), (29,18), (29,17), (28,17),
  (28,17), (27,16), (27,16), (26,16), (26,15), (25,15), (25,15), (25,14),
  (24,14), (24,14), (23,13), (23,13), (23,13), (22,13), (22,12), (22,12),
  (21,12), (21,12), (21,11), (21,11), (20,11), (20,11), (20,11), (20,10),
  (19,10), (19,10), (19,10)
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem table_raw : ∀ i : Fin 59,
    let j := 67+i.val
    let M := (linearCuts[i.val]!).1
    let D := (linearCuts[i.val]!).2
    let C := 240*(251+j)+1
    0 < M ∧ 0 < D ∧ C*62500 < 20*M*989*j^2 ∧
      D*C*250^D+2000000*(250-j)^D < 20000*(D+100)*250^D ∧
      250^3*(250^(D+1)+20000*(M-1).choose 2*(250-j)^(D+1)) < 20*969*j^3*250^(D+1) := by decide

private theorem table_valid : ∀ i : Fin 59,
    let j := 67+i.val
    let a : ℚ := (j:ℚ)/250
    let b : ℚ := ((j:ℚ)+1)/250
    let M := (linearCuts[i.val]!).1
    let D := (linearCuts[i.val]!).2
    0 < M ∧ 0 < D ∧ 3*(1+b)+1/20000 < M*((989:ℚ)/1000)*a^2 ∧
      D*(3*(1+b)+1/20000) < D+100*(1-(1-a)^D) ∧
      1/20000+((M-1).choose 2 : ℚ)*(1-a)^(D+1) < ((969:ℚ)/1000)*a^3 := by
  intro i
  let j := 67+i.val
  let M := (linearCuts[i.val]!).1
  let D := (linearCuts[i.val]!).2
  obtain ⟨m,d,x,y,z⟩ := table_raw i
  refine ⟨m,d,?_,?_,?_⟩
  · change 3*(1+((j:ℚ)+1)/250)+1/20000 < (M:ℚ)*(989/1000)*((j:ℚ)/250)^2
    have h : (240*(251+(j:ℚ))+1)*62500 < 20*M*989*(j:ℚ)^2 := by exact_mod_cast x
    linarith
  · have bound : j≤250 := by dsimp [j]; have := i.isLt; omega
    have h : (D:ℚ)*(240*(251+j)+1)*250^D+2000000*(250-(j:ℚ))^D < 20000*(D+100)*250^D := by
      exact_mod_cast y
    change (D:ℚ)*(3*(1+((j:ℚ)+1)/250)+1/20000) < D+100*(1-(1-(j:ℚ)/250)^D)
    rw [show (1:ℚ)-(j:ℚ)/250=(250-j)/250 by ring,div_pow]
    have pos : 0 < (250:ℚ)^D := by positivity
    apply lt_of_mul_lt_mul_right (a := (250:ℚ)^D)
    · field_simp [pos.ne']; linarith
    · exact pos.le
  · have bound : j≤250 := by dsimp [j]; have := i.isLt; omega
    have h : (250:ℚ)^3*(250^(D+1)+20000*((M-1).choose 2 : ℚ)*(250-(j:ℚ))^(D+1)) <
        20*969*(j:ℚ)^3*250^(D+1) := by exact_mod_cast z
    change 1/20000+((M-1).choose 2 : ℚ)*(1-(j:ℚ)/250)^(D+1) < 969/1000*((j:ℚ)/250)^3
    rw [show (1:ℚ)-(j:ℚ)/250=(250-j)/250 by ring,div_pow]
    have pos : 0 < (250:ℚ)^(D+1) := by positivity
    apply lt_of_mul_lt_mul_right (a := (250:ℚ)^(D+1))
    · field_simp [pos.ne']; linarith
    · exact pos.le

/-- Finite verified choices for a continuous probability θ. -/
theorem linear_cut_table (θ : ℚ) (lo : 67/250 ≤ θ) (hi : θ < 126/250) :
    ∃ M D : ℕ, 0 < M ∧ 0 < D ∧
      3*(1+θ)+1/20000 < M*((989:ℚ)/1000)*θ^2 ∧
      D*(3*(1+θ)+1/20000) < D+100*(1-(1-θ)^D) ∧
      1/20000+((M-1).choose 2 : ℚ)*(1-θ)^(D+1) < ((969:ℚ)/1000)*θ^3 := by
  let j := ⌊250*θ⌋₊
  have pos : 0 ≤ 250*θ := by linarith
  have jl := Nat.floor_le pos
  have ju := Nat.lt_floor_add_one (250*θ)
  change (j:ℚ) ≤ _ at jl
  change _ < (j:ℚ)+1 at ju
  have ji : (67:ℚ) ≤ j := by
    by_contra! h
    have hn : j < 67 := by exact_mod_cast h
    have hu : (j:ℚ) ≤ 66 := by exact_mod_cast (show j≤66 by omega)
    linarith
  have jj : (j:ℚ)<126 := by linarith
  have jl' : 67 ≤ j := by exact_mod_cast ji
  have ju' : j < 126 := by exact_mod_cast jj
  let i : Fin 59 := ⟨j-67,by omega⟩
  let M := (linearCuts[i.val]!).1
  let D := (linearCuts[i.val]!).2
  obtain ⟨hm,hd,hA,hB,hC⟩ := table_valid i
  rw [show 67+i.val=j by dsimp [i]; omega] at hA hB hC
  let a : ℚ := (j:ℚ)/250
  let b : ℚ := ((j:ℚ)+1)/250
  have aθ : a ≤ θ := by dsimp [a]; linarith
  have θb : θ ≤ b := by dsimp [b]; linarith
  have a₀ : 0 ≤ a := by dsimp [a]; positivity
  have θ₁ : 0 ≤ 1-θ := by linarith
  have monot (m : ℕ) : (1-θ)^m ≤ (1-a)^m := pow_le_pow_left₀ θ₁ (by linarith) _
  change 3*(1+b)+1/20000 < (M:ℚ)*(989/1000)*a^2 at hA
  change (D:ℚ)*(3*(1+b)+1/20000)<D+100*(1-(1-a)^D) at hB
  change 1/20000+((M-1).choose 2 : ℚ)*(1-a)^(D+1)<969/1000*a^3 at hC
  refine ⟨M,D,hm,hd,?_,?_,?_⟩
  · have mul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀ aθ 2)
      (by positivity : 0 ≤ (M:ℚ)*(989/1000))
    linarith
  · have h := mul_le_mul_of_nonneg_left (show 3*(1+θ)+1/20000 ≤ 3*(1+b)+1/20000 by linarith) (Nat.cast_nonneg (α := ℚ) D)
    have m := monot D; linarith
  · have left := mul_le_mul_of_nonneg_left (monot (D+1)) (Nat.cast_nonneg (α := ℚ) ((M-1).choose 2))
    have right := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a₀ aθ 3) (by norm_num : (0:ℚ) ≤ 969/1000)
    linarith

end Tau4Covering
