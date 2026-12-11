module

public import Tau4Covering.PeelingTail
public import Tau4Covering.ReferenceLower
import Mathlib.Tactic.Ring

/-! # Uniform estimates for the peeled tail when n ≥ 2k² -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private theorem bernoulli_nat (w a : ℕ) (ha : a ≤ w) :
    (w-a)*w^a ≤ w*(w-1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have prev := ih (by omega)
    have h : (w-(a+1))*w ≤ (w-a)*(w-1) := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le ha
      rw [show a+1+z-(a+1)=z by omega,show a+1+z-a=z+1 by omega,show a+1+z-1=a+z by omega]
      ring_nf; omega
    rw [pow_succ,pow_succ]
    calc
      _ = ((w-(a+1))*w)*w^a := by ac_rfl
      _ ≤ ((w-a)*(w-1))*w^a := Nat.mul_le_mul_right _ h
      _ = ((w-a)*w^a)*(w-1) := by ac_rfl
      _ ≤ (w*(w-1)^a)*(w-1) := Nat.mul_le_mul_right _ prev
      _ = _ := by ac_rfl

private theorem power_shift (j : ℕ) : (j+1)^j ≤ 4*j^j := by
  have half (a : ℕ) (h : 2*a ≤ j+1) : (j+1)^a ≤ 2*j^a := by
    have hh := bernoulli_nat (j+1) a (by omega)
    rw [Nat.add_sub_cancel] at hh
    apply Nat.le_of_mul_le_mul_left (c := j+1) _ (by omega)
    calc
      _ ≤ (2*(j+1-a))*(j+1)^a := Nat.mul_le_mul_right _ (by omega)
      _ = 2*((j+1-a)*(j+1)^a) := by ac_rfl
      _ ≤ 2*((j+1)*j^a) := Nat.mul_le_mul_left _ hh
      _ = _ := by ac_rfl
  have h₁ := half (j/2) (by omega)
  have h₂ := half (j-j/2) (by omega)
  have h := Nat.mul_le_mul h₁ h₂
  rw [← pow_add,show 2*j^(j/2)*(2*j^(j-j/2))=4*(j^(j/2)*j^(j-j/2)) by ring,← pow_add,
    show j/2+(j-j/2)=j by omega] at h
  exact h

private theorem four_product (a b : ℕ) : 4*a*b ≤ (a+b)^2 := by
  rcases le_total a b with h | h
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h; ring_nf; omega
  · obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h; ring_nf; omega

private theorem layer_cost_step {n k j : ℕ} (hk : 100 ≤ k) (hn : 2*k^2 ≤ n) (hj : j < k) :
    4*((j+1)^(j+1)*(n-(j+1)).choose (k-(j+1))) ≤ 3*(j^j*(n-j).choose (k-j)) := by
  have hkn : k ≤ n := by have := Nat.mul_le_mul_right k hk; rw [Nat.pow_two] at hn; omega
  have choose_eq := Nat.add_one_mul_choose_eq (n-(j+1)) (k-(j+1))
  rw [show n-(j+1)+1=n-j by omega, show k-(j+1)+1=k-j by omega] at choose_eq
  have hab := four_product (j+1) (k-j)
  rw [show j+1+(k-j)=k+1 by omega] at hab
  have hkk := Nat.mul_le_mul_right k hk
  have exp : (k+1)^2=k^2+2*k+1 := by ring
  rw [exp] at hab
  have hcost : 16*(j+1)*(k-j) ≤ 3*(n-j) := by
    rw [show 16*(j+1)*(k-j)=4*(4*(j+1)*(k-j)) by ring]
    rw [Nat.pow_two] at hn hab; omega
  apply Nat.le_of_mul_le_mul_right (c := n-j) _ (by omega)
  rw [pow_succ (j+1) j]
  calc
    _ = (j+1)^j * (4*(j+1)*((n-j)*(n-(j+1)).choose (k-(j+1)))) := by ac_rfl
    _ ≤ (4*j^j) * (4*(j+1)*((n-j)*(n-(j+1)).choose (k-(j+1)))) := Nat.mul_le_mul_right _ (power_shift j)
    _ = (16*(j+1)*(k-j))*(j^j*(n-j).choose (k-j)) := by rw [choose_eq]; ring
    _ ≤ (3*(n-j))*(j^j*(n-j).choose (k-j)) := Nat.mul_le_mul_right _ hcost
    _ = _ := by ac_rfl

theorem peeling_tail_bound {n k m : ℕ} (hk : 100 ≤ k) (hn : 2*k^2 ≤ n) (hm : m ≤ k) :
    peelingTail n k m ≤ 4*(m^m*(n-m).choose (k-m)) := by
  have endzero : peelingTail n k (k+1)=0 := by
    unfold peelingTail
    have he : (range (k+1)).filter (k+1 ≤ ·) = ∅ := by ext j; simp
    rw [he,sum_empty]
  have aux (l j : ℕ) (h : j+l=k) : peelingTail n k j ≤ 4*(j^j*(n-j).choose (k-j)) := by
    induction l generalizing j with
    | zero =>
      simp only [Nat.add_zero] at h; subst j
      rw [peelingTail_next le_rfl,endzero]; omega
    | succ l ih =>
      have hh := ih (j+1) (by omega)
      have hnext := layer_cost_step hk hn (by omega : j<k)
      rw [peelingTail_next (by omega : j≤k)]; omega
  exact aux (k-m) m (by omega)

/-- The peeled tail is small enough for the final core budget. -/
theorem tail_below_budget {n k : ℕ} (hk : 1000 ≤ k) (hn : 2*k^2 ≤ n) :
    10*peelingTail n k 7 ≤ (n-1-k).choose (k-4) := by
  let b := n-1-k
  have hs := Nat.mul_le_mul_right k hk
  have hkn : 1000*k ≤ n := by rw [Nat.pow_two] at hn; omega
  have hmult := Nat.mul_le_mul (Nat.sub_le k 6) (Nat.sub_le k 7)
  have hh : 2*(k-6)*(k-7) ≤ n-7 := by
    have hu := Nat.mul_le_mul_right k (Nat.sub_le k 6)
    have h' := Nat.mul_le_mul_left (k-6) (Nat.sub_le k 7)
    have e : (k-6)*k+6*k=k*k := by rw [← Nat.add_mul,show k-6+6=k by omega]
    rw [Nat.pow_two] at hn; rw [Nat.mul_assoc]; omega
  have keep := choose_keep_half (a := n-7) (h := k-6) (r := k-7) (by omega) (by omega) (by omega) hh
  rw [show n-7-(k-6)=b by dsimp [b]; omega] at keep
  have step (i : ℕ) (hc : i+1 ≤ k) : k*b.choose i ≤ b.choose (i+1) := by
    have hh := Nat.mul_le_mul_left k hc
    have hi : k*(i+1) ≤ b-i := by dsimp [b]; rw [Nat.pow_two] at hn; omega
    apply Nat.le_of_mul_le_mul_right (c := i+1) _ (by omega)
    rw [Nat.choose_succ_right_eq,show k*b.choose i*(i+1)=b.choose i*(k*(i+1)) by ac_rfl]
    exact Nat.mul_le_mul_left _ hi
  have h1 := step (k-7) (by omega)
  have h2 := step (k-6) (by omega)
  have h3 := step (k-5) (by omega)
  rw [show k-7+1=k-6 by omega] at h1
  rw [show k-6+1=k-5 by omega] at h2
  rw [show k-5+1=k-4 by omega] at h3
  have c1 := (Nat.mul_le_mul_right (b.choose (k-7)) hk).trans h1
  have c2 := (Nat.mul_le_mul_right (b.choose (k-6)) hk).trans h2
  have c3 := (Nat.mul_le_mul_right (b.choose (k-5)) hk).trans h3
  have tail := peeling_tail_bound (by omega : 100 ≤ k) hn (by omega : 7 ≤ k)
  change 10*peelingTail n k 7 ≤ b.choose (k-4)
  omega

end Tau4Covering
