module

public import Tau4Covering.LongCounts
import Mathlib.Tactic.Ring

/-! # Quantitative form of the large-ground tail estimate in §9 -/

@[expose] public section

namespace Tau4Covering
open Finset

/-- Relative to (k−1) binom(n,k−4), the relative error in T is at most
(2k+1)(k−4)/n. This also distinguishes the coefficient for a fixed k. -/
theorem reference_tail_approximation {n k : ℕ} (hk : 5≤k) (hn : 3*k≤n) :
    let T := referenceTail (n-1-k) k
    let B := (k-1)*n.choose (k-4)
    T≤B ∧ n*(B-T)≤(2*k+1)*(k-4)*B := by
  let v := n-1-k; let t := k-4
  let T := referenceTail v k; let U := n.choose t
  let H := 2*k+1
  have ht : 0<t := by dsimp [t]; omega
  have exactT := box_single (v-1) (k-3) (k-1) (by dsimp [v]; omega)
  rw [show v-1-(k-1)=v-k by omega] at exactT
  change boxCount (v-1) (k-3) [k-1]=T at exactT
  rw [show k-3=t+1 by dsimp [t]; omega,box_succ] at exactT
  simp only [box_nil] at exactT
  have low := sum_le_sum (s := range (k-1)) (fun j hj => Nat.choose_le_choose t
    (show n-H≤v-1-(j+1) by have h := mem_range.mp hj; dsimp [v,H]; omega))
  have hi := sum_le_sum (s := range (k-1)) (fun (j : ℕ) _ => Nat.choose_le_choose t
    (show v-1-(j+1)≤n by dsimp [v]; omega))
  rw [sum_const_nat (fun _ _ => rfl),card_range,exactT] at low
  rw [sum_const_nat (fun _ _ => rfl),card_range,exactT] at hi
  change T≤(k-1)*U at hi
  have drop := choose_drop n H t (by dsimp [H]; omega) ht
  change U ≤ (n-H).choose t+H*(n-1).choose (t-1) at drop
  have cost := Nat.mul_le_mul_left (k-1) drop
  rw [Nat.mul_add] at cost
  have gap : (k-1)*U-T≤(k-1)*(H*(n-1).choose (t-1)) := by omega
  have id := Nat.add_one_mul_choose_eq (n-1) (t-1)
  rw [show n-1+1=n by omega,show t-1+1=t by omega] at id
  change n*(n-1).choose (t-1)=U*t at id
  change T≤(k-1)*U ∧ n*((k-1)*U-T)≤H*t*((k-1)*U)
  refine ⟨hi,(Nat.mul_le_mul_left n gap).trans_eq ?_⟩
  calc _ = (k-1)*H*(n*(n-1).choose (t-1)) := by ring
       _ = _ := by rw [id]; ring

end Tau4Covering
