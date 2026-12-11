module

public import Tau4Covering.LongBinomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! # The numerical defect comparisons (N1–N4) -/

@[expose] public section

namespace Tau4Covering

open Finset

def gain (v k c : ℕ) := boxCount (v+c) (k-1) [c-1,k-15,k-15]

/-- Upper bounds for the covers missing a part of defect c. -/
def tailBound (v k c : ℕ) :=
  if c=0 then 0 else if c=1 then min ((v-1).choose (k-3)) (k*(v-2).choose (k-4))
  else min (boxCount (v+c) (k-1) [c,c]) (c^2*k*(v+c-3).choose (k-4))

private theorem first_only_loss {w r a b : ℕ} (hr : 0 < r) (room : a+2*b ≤ w) :
    boxCount w r [a] ≤ boxCount w r [a,b,b]+2*a*(w-b-1).choose (r-1) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_comm 1 s]
  simp only [box_succ,box_nil,Nat.add_sub_cancel]
  have step (i : ℕ) (hi : i ∈ range a) :
      (w-(i+1)).choose s ≤ boxCount (w-(i+1)) s [b,b]+2*(w-b-1).choose s := by
    have hh := box_two (w-(i+1)) s b b (by have := mem_range.mp hi; omega)
    have hm := Nat.choose_le_choose s (show w-(i+1)-b ≤ w-b-1 by omega)
    omega
  have hh := sum_le_sum step
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),card_range] at hh
  simpa only [show a*(2*(w-b-1).choose s)=2*a*(w-b-1).choose s by ac_rfl] using hh

private theorem positives_in_front {v k c g : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v)
    (hg : g ≤ c) (hsize : g ≤ 9) :
    (∑ j ∈ range g, (9-(j+1)))*v.choose (k-2) ≤ 9*(v.choose (k-1)-(v-c).choose (k-1)) := by
  by_cases hc : c ≤ v
  · have row (i : ℕ) (hi : i ∈ range g) :
        (9-(i+1))*v.choose (k-2) ≤ 9*(v-(i+1)).choose (k-2) := by
      simpa using box_delete [] (t := k-2) (v := v) (by omega) (show i+1 ≤ 9 by have := mem_range.mp hi; omega)
        (by simp; omega)
    have hh := sum_le_sum row
    rw [← sum_mul,← mul_sum] at hh
    have h := box_mono_blocks v (k-1) (List.Forall₂.cons hg .nil)
    rw [box_single _ _ _ hc] at h
    conv_lhs at h => rw [show k-1=k-2+1 by omega,box_succ]
    simp only [box_nil] at h
    exact hh.trans (Nat.mul_le_mul_left _ h)
  · have h' : g ≤ v := by omega
    have row (i : ℕ) (hi : i ∈ range g) :
        (9-(i+1))*v.choose (k-2) ≤ 9*(v-(i+1)).choose (k-2) := by
      simpa using box_delete [] (t := k-2) (v := v) (by omega) (show i+1 ≤ 9 by have := mem_range.mp hi; omega)
        (by simp; omega)
    have h := box_single v (k-1) g h'
    conv_lhs at h => rw [show k-1=k-2+1 by omega,box_succ]
    have hh := sum_le_sum row
    simp only [box_nil] at h
    rw [← sum_mul,← mul_sum,h] at hh
    rw [show v-c=0 by omega,Nat.choose_eq_zero_of_lt (by omega : 0 < k-1),Nat.sub_zero]
    omega

private theorem high_defect {v k c : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (hc : 2 ≤ c) (hc' : c ≤ 15)
    (high : 6*v ≤ k*(k-4)) :
    let D := pointLoss v k
    (c=2 → 2*tailBound v k c+D ≤ 2*gain v k c) ∧
    (3 ≤ c → 4*tailBound v k c+5*D ≤ 4*gain v k c) := by
  let r := k-1
  let K := k-15
  let B := v.choose (k-2)
  let η := boxCount (v+c) r [c,c]
  let Γ := gain v k c
  let δ := v.choose r-(v-c).choose r
  let err := (v+c-K-1).choose (k-2)
  have he := first_only_loss (w := v+c) (r := r) (a := c-1) (b := K) (by dsimp [r]; omega) (by dsimp [K]; omega)
  rw [box_single _ _ _ (by omega),show v+c-(c-1)=v+1 by omega,show r-1=k-2 by dsimp [r]; omega] at he
  change (v+c).choose r-(v+1).choose r ≤ Γ+2*(c-1)*err at he
  have h₂ := box_two (v+c) r c c (by omega)
  rw [show v+c-c=v by omega] at h₂
  change η+v.choose r+v.choose r=(v+c).choose r+(v-c).choose r at h₂
  have pas : (v+1).choose r = v.choose r + B := by
    have h := Nat.choose_succ_succ' v (k-2)
    rw [show k-2+1=r by dsimp [r]; omega] at h
    exact h.trans (Nat.add_comm ..)
  have base : δ+η ≤ Γ + 2*(c-1)*err + B := by
    have h := Nat.choose_le_choose r (Nat.sub_le v c)
    dsimp [δ]; omega
  have bound : 64*err ≤ B := (Nat.mul_le_mul_left _ (Nat.choose_le_choose (k-2)
    (show v+c-K-1 ≤ v-(k-29) by dsimp [K]; omega))).trans (long_avoid64 hk hv high)
  have hD : pointLoss v k ≤ B := by
    have h := box_two v (k-2) k k (by omega)
    have hh := Nat.choose_le_choose (k-2) (show v-k-k ≤ v-k by omega)
    change pointLoss v k+_+_ = B+_ at h
    omega
  have ht : tailBound v k c ≤ η := by simp only [tailBound,show c≠0 by omega,show c≠1 by omega,ite_false]; exact min_le_left ..
  have price (g : ℕ) (hg : g ≤ c) (hs : g ≤ 9) := positives_in_front hk hv hg hs
  constructor
  · rintro rfl
    have h := price 2 le_rfl (by decide)
    rw [show (∑ j ∈ range 2, (9-(j+1)))=15 by decide] at h
    change 15*B ≤ 9*δ at h
    change _ ≤ 2*Γ
    omega
  · intro hc₃
    change _ ≤ 4*Γ
    by_cases h3 : c=3
    · subst c
      have h := price 3 le_rfl (by decide)
      rw [show (∑ j ∈ range 3, (9-(j+1)))=21 by decide] at h
      change 21*B ≤ 9*δ at h
      omega
    · have h := price 4 (by omega) (by decide)
      rw [show (∑ j ∈ range 4, (9-(j+1)))=26 by decide] at h
      change 26*B ≤ 9*δ at h
      have err' := Nat.mul_le_mul_right err (by omega : 2*(c-1) ≤ 28)
      omega

private theorem sparse_upper {v k c : ℕ} (hk : 1000 ≤ k) (_hv : 11*k-1 ≤ v) (hc : c ≤ 15)
    (low : k*(k-4) ≤ 6*v) : 10*(v+c-3).choose (k-4) ≤ 11*v.choose (k-4) := by
  let t := k-4
  have h := Nat.mul_le_mul_right t hk
  have hv' : 132*t ≤ v := by change k*t ≤ 6*v at low; omega
  let w := v+12
  have eq := Nat.add_one_mul_choose_eq (w-1) (t-1)
  rw [show w-1+1=w by dsimp [w],show t-1+1=t by dsimp [t]; omega] at eq
  have hh : 132*(w-1).choose (t-1) ≤ w.choose t := by
    apply Nat.le_of_mul_le_mul_right (c := t) _ (by dsimp [t]; omega)
    rw [← eq,show 132*(w-1).choose (t-1)*t=132*t*(w-1).choose (t-1) by ac_rfl]
    exact Nat.mul_le_mul_right _ (by dsimp [w]; omega)
  have drop := choose_drop w 12 t (by dsimp [w]; omega) (by dsimp [t]; omega)
  rw [show w-12=v by dsimp [w]; omega] at drop
  have mono := Nat.choose_le_choose t (show v+c-3 ≤ w by dsimp [w]; omega)
  change 10*(v+c-3).choose t ≤ 11*v.choose t
  omega

private theorem sparse_defect {v k c : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (hc : 2 ≤ c) (hc' : c ≤ 15)
    (low : k*(k-4) ≤ 6*v) :
    let D := pointLoss v k
    (c=2 → 2*tailBound v k c+D ≤ 2*gain v k c) ∧
    (3 ≤ c → 4*tailBound v k c+5*D ≤ 4*gain v k c) := by
  let D := pointLoss v k
  let Γ := gain v k c
  let η := tailBound v k c
  let B := v.choose (k-4)
  have grow : 97*((c-1)*D) ≤ 100*Γ := by
    have h (i : ℕ) (hi : i ∈ range (c-1)) : 97*D ≤ 100*boxCount (v+c-(i+1)) (k-2) [k-15,k-15] :=
      (shrink_scale hk le_rfl le_rfl).trans (Nat.mul_le_mul_left _ (box_mono_ground
        (by have := mem_range.mp hi; omega : v ≤ v+c-(i+1)) _ _))
    have hh := sum_le_sum h
    rw [sum_const_nat (fun _ _ => rfl),card_range,← mul_sum] at hh
    change _ ≤ 100*boxCount (v+c) (k-1) [c-1,k-15,k-15]
    rw [show k-1=k-2+1 by omega,box_succ]
    simpa [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hh
  have upper := sparse_upper hk hv hc' low
  have point := sparse_point_loss hk low
  change k^2*B ≤ 45*D at point
  have ht : η ≤ c^2*k*(v+c-3).choose (k-4) := by
    simp only [η,tailBound,show c≠0 by omega,show c≠1 by omega,ite_false]; exact min_le_right ..
  have tail : 2000*η ≤ 99*c^2*D := by
    have sump := Nat.mul_le_mul_left (c^2*k) upper
    have lhs := Nat.mul_le_mul_left (10*k) ht
    have upper' := Nat.mul_le_mul_left k sump
    have point' := Nat.mul_le_mul_left (11*c^2) point
    have compare : (10*k)*η ≤ 495*c^2*D := calc
      _ ≤ _ := lhs
      _ = k*(c^2*k*(10*(v+c-3).choose (k-4))) := by ring
      _ ≤ k*(c^2*k*(11*B)) := upper'
      _ = (11*c^2)*(k^2*B) := by ring
      _ ≤ (11*c^2)*(45*D) := point'
      _ = _ := by ring
    have hl := Nat.mul_le_mul_right η (show 10000 ≤ 10*k by omega)
    have hc : 495*c^2*D = 5*(99*c^2*D) := by ring
    omega
  constructor
  · rintro rfl
    change 2*η+D ≤ 2*Γ
    omega
  · intro hc₃
    have par : 2500+99*c^2 ≤ 1940*(c-1) := by
      interval_cases c <;> decide
    have hp := Nat.mul_le_mul_right D par
    rw [Nat.add_mul, Nat.mul_assoc 1940] at hp
    change 4*η+5*D ≤ 4*Γ
    omega

theorem defect_price {v k c : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (hc : 2 ≤ c) (hc' : c ≤ 15) :
    (c=2 → 2*tailBound v k c+pointLoss v k ≤ 2*gain v k c) ∧
    (3 ≤ c → 4*tailBound v k c+5*pointLoss v k ≤ 4*gain v k c) := by
  rcases le_total (6*v) (k*(k-4)) with h | h
  · exact high_defect hk hv hc hc' h
  · exact sparse_defect hk hv hc hc' h

/-- N3 for the one-point defect. -/
theorem unit_defect_price {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) :
    4*tailBound v k 1 ≤ 4*referenceTail v k + pointLoss v k := by
  rcases le_total (6*v) (k*(k-4)) with high | low
  · have η : tailBound v k 1 ≤ (v-1).choose (k-3) := by simp [tailBound]
    have base := dense_point_loss hk hv high
    have hmono := Nat.choose_le_choose (k-3) (Nat.sub_le v k)
    have hstep := Nat.choose_succ_right_eq v (k-3)
    rw [show k-3+1=k-2 by omega] at hstep
    have hratio : 8*v.choose (k-3) ≤ v.choose (k-2) := by
      apply Nat.le_of_mul_le_mul_right (c := k-2) _ (by omega)
      rw [hstep,show 8*v.choose (k-3)*(k-2)=v.choose (k-3)*(8*(k-2)) by ac_rfl]
      exact Nat.mul_le_mul_left _ (by omega)
    dsimp [referenceTail]; omega
  · have η : tailBound v k 1 ≤ k*(v-2).choose (k-4) := by simp [tailBound]
    have hmon := Nat.mul_le_mul_left k (Nat.choose_le_choose (k-4) (Nat.sub_le v 2))
    have hD := sparse_point_loss hk low
    have hp := Nat.mul_le_mul_right k (show 180 ≤ k by omega)
    rw [← Nat.pow_two] at hp
    have hmul := Nat.mul_le_mul_right (v.choose (k-4)) hp
    rw [Nat.mul_assoc 180] at hmul
    omega

end Tau4Covering
