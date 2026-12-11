module

public import Tau4Covering.ReferenceCount
public import Tau4Covering.BinomialSteps
public import Tau4Covering.Loss
import Mathlib.Tactic.Ring

/-! # Lower bounds on the FOT family for comparison with the diversity bound -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- Count a subfamily by requiring exactly one point in a smaller subblock
of each base. The other k-4 points are unrestricted outside the subblocks. -/
theorem Config.subblocks_lower {n k : ℕ} (c : Config (Fin n) k) (hk : 4 ≤ k)
    (m : ℕ) (hm : m ≤ k-1) :
    m^3*(n-1-3*m).choose (k-4) ≤ c.family.card := by
  let V := (univ : Finset (Fin n)).erase c.center
  have sub (A : Finset (Fin n)) (h : c.center ∉ A) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,h⟩
  have hh := c.transversal_count (by omega) (sub _ c.outside.1) (sub _ c.outside.2.1) (sub _ c.outside.2.2)
  have he := box_mono_blocks V.card (k-1) (as := [m,m,m]) (bs := [k-1,k-1,k-1])
    (.cons hm (.cons hm (.cons hm .nil)))
  have hb := box_lower_product [m,m,m] V.card (k-1) (by simp; omega)
  simp only [List.prod_cons,List.prod_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Nat.mul_one,Nat.reduceAdd] at hb
  have hv : V.card=n-1 := by simp [V,card_erase_of_mem]
  rw [← Nat.mul_assoc,show m*m*m = m^3 by ring,show m+(m+m) = 3*m by omega,
    show k-1-3=k-4 by omega] at hb
  rw [Config.family,card_star _ _ _ _ (fun _ => c.outside_core),c.card_core]
  change _ ≤ 6+(coversOf V (k-1) c.core).card
  rw [← hv]; omega

private theorem medium_small_ratio {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n) (hmax : n ≤ 450*k)
    (c : Config (Fin n) k) : 6*(n-1).choose (k-2) < c.family.card := by
  let a := n-k
  let r := k-1
  let B := (n-1).choose r
  let X := a.choose r
  let H := (n-1).choose (r-1)
  have hr : 999 ≤ r := by dsimp [r]; omega
  have hra : r ≤ a := by dsimp [r,a]; omega
  have low := c.lower_bound_three_blocks (by omega)
  change 6+B ≤ c.family.card + 3*X at low
  have eq := Nat.choose_succ_right_eq (n-1) (r-1)
  rw [show r-1+1=r by omega] at eq
  change B*r=H*(n-1-(r-1)) at eq
  have rat (p : ℕ) (hp : p*r ≤ n-1-(r-1)) : p*H ≤ B := by
    apply Nat.le_of_mul_le_mul_right (c := r) _ (by omega)
    rw [eq,show p*H*r=H*(p*r) by ac_rfl]; exact Nat.mul_le_mul_left _ hp
  have rk : r-1=k-2 := by dsimp [r]; omega
  rw [← rk]; change 6*H < c.family.card
  by_cases hn' : n ≤ 30*k
  · have h₁ := rat 11 (by dsimp [r]; omega)
    have hcost : 7*(a+1-r) ≤ r*r := by
      have hh := Nat.mul_le_mul_right r hr
      dsimp [a,r] at *; omega
    have hh := choose_factor_step (p := 7) (q := 1) (a := a) (r := r) (h := r) (by omega) hra (by simpa using hcost)
    rw [show a+r=n-1 by dsimp [a,r]; omega] at hh
    change 8*X ≤ 1*B at hh
    omega
  · let h := r/2
    have hq : 499 ≤ h := by dsimp [h]; omega
    have hg : n ≤ h*r := by
      have hh := Nat.mul_le_mul_right r hq
      dsimp [r] at *; omega
    have h₁ := rat 29 (by dsimp [r]; omega)
    have step (i : ℕ) (hh : i ≤ h) :
        2*(a+i).choose r ≤ (a+i+h).choose r := by
      have hR : r ≤ a+i := by omega
      have hI : a+i+1-r ≤ n := by dsimp [h,a,r] at *; omega
      simpa using choose_factor_step (p := 1) (q := 1) (by omega : 0 < r) hR
        (by simpa using hI.trans hg)
    have h₂ := step 0 (Nat.zero_le _)
    have h₃ := step h le_rfl
    simp only [Nat.add_zero] at h₂
    have h₄ := Nat.choose_le_choose r (by dsimp [a,h,r]; omega : a+h+h ≤ n-1)
    change 2*X ≤ _ at h₂
    change _ ≤ B at h₄
    omega

private theorem chunk_product {n k m : ℕ} (hk : 1000 ≤ k) (hm : 224 ≤ m)
    (hn : n ≤ (2*m+4)*k) :
    48*(n*n) < m^3*((k-3)*(k-3)) := by
  have h : 10*n ≤ 21*m*(k-3) := by
    apply (Nat.mul_le_mul_left 10 hn).trans
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 1000+a-3=997+a by omega]
    ring_nf; omega
  have hh := Nat.pow_le_pow_left h 2
  have e : (10*n)^2=100*(n*n) := by ring
  have e' : (21*m*(k-3))^2 = 441*(m^2*((k-3)*(k-3))) := by ring
  rw [e,e'] at hh
  have positive : 0 < m^2*((k-3)*(k-3)) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
  have more := Nat.mul_lt_mul_of_pos_right (show 48*441 < 100*m by omega) positive
  have eq : 100*m*(m^2*((k-3)*(k-3))) = 100*(m^3*((k-3)*(k-3))) := by ring
  rw [eq,Nat.mul_assoc 48 441] at more
  omega

/-- Uniformly up to n = 2k² the second branch of the diversity dichotomy
is strictly smaller than the FOT construction, with one additional layer to spare. -/
theorem Config.gt_six_layers {n k : ℕ} (c : Config (Fin n) k) (hk : 1000 ≤ k)
    (hn : 12*k ≤ n) (hmax : n ≤ 2*k^2) : 6*(n-1).choose (k-2) < c.family.card := by
  by_cases small : n ≤ 450*k
  · exact medium_small_ratio hk hn small c
  let q := n/(2*k)
  let m := q-1
  have q₀ : 225 ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).mpr (by omega)
  have hq := Nat.div_mul_le_self n (2*k)
  change q*(2*k) ≤ n at hq
  have nq : n < (q+1)*(2*k) := by
    by_contra! h
    have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*k)).mpr h
    change q+1 ≤ q at this; omega
  have eq : m+1=q := by dsimp [m]; omega
  have sm : m ≤ k-1 := by
    have hh : q*(2*k) ≤ k*(2*k) := hq.trans (by simpa [Nat.pow_two,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hmax)
    have := Nat.le_of_mul_le_mul_right hh (by omega)
    omega
  have hm : 224 ≤ m := by omega
  have hcost : 48*(n*n) < m^3*((k-3)*(k-3)) := chunk_product hk hm (by
    rw [← eq] at nq
    rw [show (m+1+1)*(2*k)=(2*m+4)*k by ring] at nq
    omega)
  have room : 2*m*k ≤ n := by
    have hh := (Nat.mul_le_mul_right (2*k) (show m ≤ q by omega)).trans hq
    simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using hh
  have cm : 2*m*(k-3)+6*m ≤ n := by
    have e : 2*m*(k-3)+6*m=2*m*k := by
      rw [show k=(k-3)+3 by omega] at ⊢
      simp only [Nat.add_sub_cancel]; ring
    rwa [e]
  have keep := choose_keep_blocks (a := n-1) (h := m) (r := k-4) 3 (by omega)
    (by omega) (by
      have hkm := Nat.mul_le_mul_left (2*m) (show k-4 ≤ k-3 by omega)
      omega)
  let H := (n-1).choose (k-2)
  let E := (n-1).choose (k-4)
  have h₁ := Nat.choose_succ_right_eq (n-1) (k-3)
  have h₂ := Nat.choose_succ_right_eq (n-1) (k-4)
  rw [show k-3+1=k-2 by omega] at h₁
  rw [show k-4+1=k-3 by omega] at h₂
  have hmul : H*((k-3)*(k-3)) ≤ E*(n*n) := by
    calc
      _ ≤ H*(k-2)*(k-3) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = ((n-1).choose (k-3)*(k-3))*(n-1-(k-3)) := by rw [show H*(k-2)=_ from h₁]; ac_rfl
      _ = E*((n-1-(k-4))*(n-1-(k-3))) := by rw [h₂]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have epos : 0 < E := Nat.choose_pos (by omega)
  have price : 48*H < m^3*E := by
    apply Nat.lt_of_mul_lt_mul_right (a := (k-3)*(k-3))
    calc
      _ = 48*(H*((k-3)*(k-3))) := by ac_rfl
      _ ≤ 48*(E*(n*n)) := Nat.mul_le_mul_left _ hmul
      _ = E*(48*(n*n)) := by ac_rfl
      _ < E*(m^3*((k-3)*(k-3))) := Nat.mul_lt_mul_of_pos_left hcost epos
      _ = _ := by ac_rfl
  change E ≤ 8*(n-1-3*m).choose (k-4) at keep
  have hscale := Nat.mul_le_mul_left (m^3) keep
  rw [show m^3*(8*(n-1-3*m).choose (k-4))=8*(m^3*(n-1-3*m).choose (k-4)) by ac_rfl] at hscale
  have hlow := c.subblocks_lower (by omega) m sm
  change 6*H < _
  omega

end Tau4Covering
