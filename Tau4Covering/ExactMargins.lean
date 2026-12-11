module

public import Tau4Covering.Paper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The thresholds as stated, including non-strict near-equality -/

@[expose] public section
namespace Tau4Covering
open Finset
open scoped Classical

theorem linear_near_core_700 {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting)
    (hnear : 10000*c.family.card ≤ 10000*F.card + 7*(n-1-k).choose (k-1)) :
    (∃ x, (away F x).card < (n-k+13).choose 14) ∧
      1000000*(n-k+13).choose 14 < (n-1-k).choose (k-1) := by
  refine ⟨?_,core14_million hk hn hmax⟩
  by_contra! h
  have d := diversity_aprime (s := 14) (by omega) hn (by omega) F hs hi (by
    rwa [show n-k+14-1=n-k+13 by omega])
  rw [show n-k+14-1=n-k+13 by omega] at d
  have s := fourteen_shadow_margin hk hn hmax c
  have := Nat.choose_le_choose (k-1) (show n-1-k≤n-k by omega)
  omega

def windowDelta (k s : ℕ) : ℚ :=
  let U : ℚ := (k+s).choose (k-1)
  let P : ℚ := (k+s-1).choose (k-1)
  if s=0 then (k:ℚ)-23/2 else min (U/(s+2:ℚ)) (U-11*P)-6*s-7

theorem window_margin_iff (k s g : ℕ) : WindowMargin k s g ↔ windowDelta k s ≤ g := by
  unfold WindowMargin windowDelta
  dsimp only
  split
  · rw [← Nat.cast_le (α:=ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  · rw [sub_le_iff_le_add,sub_le_iff_le_add,min_le_iff,div_le_iff₀ (by positivity)]
    rw [← Nat.cast_le (α:=ℚ), ← Nat.cast_le (α:=ℚ) (m:=(k+s).choose (k-1))]
    push_cast
    apply or_congr
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith

theorem window_stability_exact {n k s : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (outside : ¬∃ H, F ⊆ H ∧ SixCompletion k H) :
    0 < windowDelta k s ∧
      (F.card:ℚ)+6*(k+s).choose (k-1)+windowDelta k s ≤ (n-1).choose (k-1)+6 := by
  obtain ⟨g,_,gap,bound⟩ := window_stability hk hn F sz hi ht outside
  have pos := mt (window_margin_iff k s 0).mpr (window_margin_positive hk)
  rw [Nat.cast_zero,not_le] at pos
  have r := (window_margin_iff k s g).mp gap
  have q := (Nat.cast_le (α:=ℚ)).mpr bound
  push_cast at q
  exact ⟨pos,by linarith⟩

end Tau4Covering
