module

public import Tau4Covering.LongCounts
public import Tau4Covering.ReferenceLower
public import Tau4Covering.DiversityDichotomy
import Mathlib.Tactic.Ring

/-! # A competitive family has a small core up to n = 2k² -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private theorem adjacent_ratio {b s q : ℕ} (h : q*(s+1) ≤ b-s) :
    q*b.choose s ≤ b.choose (s+1) := by
  apply Nat.le_of_mul_le_mul_right (c := s+1) _ (by omega)
  rw [Nat.choose_succ_right_eq,show q*b.choose s*(s+1)=b.choose s*(q*(s+1)) by ac_rfl]
  exact Nat.mul_le_mul_left _ h

private theorem double_growth (b h r : ℕ) (hbr : 2*r ≤ b) :
    (b+h).choose r ≤ 2^h*b.choose r := by
  cases r with
  | zero => simp only [Nat.choose_zero_right,Nat.mul_one]; exact Nat.pow_pos (by decide)
  | succ r =>
    induction h with
    | zero => simp
    | succ h ih =>
      have hh := Nat.choose_le_succ_of_lt_half_left (r := r) (n := b+h) (by omega)
      have hp := Nat.choose_succ_succ' (b+h) r
      rw [show b+(h+1)=b+h+1 by omega,hp,pow_succ,
        show 2^h*2*b.choose (r+1)=2*(2^h*b.choose (r+1)) by ac_rfl]
      omega

private theorem rank_growth (b s u : ℕ) (h : 11*(s+u) ≤ b) :
    10^u*b.choose s ≤ b.choose (s+u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have prev := ih (by omega)
    have next := adjacent_ratio (b := b) (s := s+u) (q := 10) (by omega)
    rw [pow_succ, show 10^u*10*b.choose s=10*(10^u*b.choose s) by ac_rfl]
    exact (Nat.mul_le_mul_left 10 prev).trans next

private theorem pow_rank_gap {q : ℕ} (hq : 40 ≤ q) :
    2000*8^q ≤ 10^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q _ ih =>
    rw [pow_succ,pow_succ,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ ih).trans (Nat.mul_le_mul_left _ (by decide))

private theorem fixed_cut {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n) (hn₂ : 2*n ≤ k^2) :
    let b := n-1-k
    let s := 3*((k-4)/4)+1
    100*(b+s).choose s ≤ b.choose (k-4) ∧
      301*(n-k).choose (k-1)+100*(b+s).choose s < 100*(b+s).choose (k-1) := by
  dsimp only
  let b := n-1-k
  let r := k-1
  let q := (k-4)/4
  let s := 3*q+1
  let a := n-k
  have hq : 249 ≤ q := by dsimp [q]; omega
  have qk : 4*q+4 ≤ k ∧ k ≤ 4*q+7 := by dsimp [q]; omega
  have hem : 2*s ≤ b := by dsimp [s,b]; omega
  have hgap := rank_growth b s (k-4-s) (by dsimp [s,b]; omega)
  rw [show s+(k-4-s)=k-4 by dsimp [s]; omega] at hgap
  have bound := double_growth b s s hem
  have hpow : 100*2^s ≤ 10^(k-4-s) := by
    have e : 2^s = 2*8^q := by
      dsimp [s]; rw [pow_succ,pow_mul]; simp [Nat.mul_comm]
    have lo : q-1 ≤ k-4-s := by dsimp [s]; omega
    have hh := pow_rank_gap (show 40 ≤ q by omega)
    have eq : 10^q = 10*10^(q-1) := by
      conv_lhs => rw [show q=q-1+1 by omega,pow_succ,Nat.mul_comm]
    rw [eq] at hh
    rw [e]
    exact (by omega : 100*(2*8^q) ≤ 10^(q-1)).trans (Nat.pow_le_pow_right (by decide) lo)
  have cut : 100*(b+s).choose s ≤ b.choose (k-4) := calc
    _ ≤ 100*(2^s*b.choose s) := Nat.mul_le_mul_left _ bound
    _ = (100*2^s)*b.choose s := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hpow
    _ ≤ _ := hgap
  refine ⟨cut,?_⟩
  have cmp : b.choose (k-4) ≤ a.choose r := by
    have step {j : ℕ} (hj : j ≤ r) : b.choose j ≤ b.choose (j+1) :=
      Nat.choose_le_succ_of_lt_half_left (by dsimp [b,r] at *; omega)
    have t₁ := step (j := k-4) (by dsimp [r]; omega)
    have t₂ := step (j := k-3) (by dsimp [r]; omega)
    have t₃ := step (j := k-2) (by dsimp [r]; omega)
    rw [show k-4+1=k-3 by omega] at t₁
    rw [show k-3+1=k-2 by omega] at t₂
    rw [show k-2+1=r by dsimp [r]; omega] at t₃
    exact t₁.trans (t₂.trans (t₃.trans (Nat.choose_le_choose r (by dsimp [a,b]; omega))))
  have hcost : 9*n ≤ 20*q*r := by
    have upper := Nat.pow_le_pow_left qk.2 2
    have hpoly : 9*(4*q+7)^2 ≤ 40*q*(4*q+3) := by
      obtain ⟨z,he⟩ := Nat.exists_eq_add_of_le hq
      rw [he]; ring_nf; omega
    have rhs := Nat.mul_le_mul_left (40*q) (by dsimp [r]; omega : 4*q+3 ≤ r)
    rw [show 40*q*r = 2*(20*q*r) by ring] at rhs
    omega
  have step (i : ℕ) (h : i ≤ 2*q) :
      29*(a+i).choose r ≤ 20*(a+i+q).choose r := by
    apply choose_factor_step (p := 9) (q := 20) (by dsimp [r]; omega) (by dsimp [a,r]; omega)
    exact (Nat.mul_le_mul_left 9 (by dsimp [a,r]; omega : a+i+1-r ≤ n)).trans hcost
  have s₁ := step 0 (by omega)
  have s₂ := step q (by omega)
  have s₃ := step (q+q) (by omega)
  rw [Nat.add_zero] at s₁
  rw [show a+(q+q)=a+q+q by omega,show a+q+q+q=b+s by dsimp [a,b,s]; omega] at s₃
  change 301*a.choose r + 100*(b+s).choose s < 100*(b+s).choose r
  have pos : 0 < a.choose r := Nat.choose_pos (by dsimp [a,r]; omega)
  omega

private theorem moderate_cut {n k : ℕ} (hk : 1000 ≤ k) (hlo : k^2 ≤ 2*n) :
    10*(n-6).choose (k-5) ≤ (n-1-k).choose (k-4) := by
  let h := (k+4)/5
  let b := n-1-k
  have hlow : 500*k ≤ n := by
    have hh := Nat.mul_le_mul_right k hk
    rw [Nat.pow_two] at hlo; omega
  have hh : 5*h ≤ k+4 ∧ k ≤ 5*h := by dsimp [h]; omega
  have cost : 2*h*(k-5) ≤ n-6-(5-1)*h := by
    have hh' := Nat.mul_le_mul_right (k-3) hh.1
    have lin : (k+4)*(k-3) ≤ k^2+4*k := (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring)
    rw [show 5*h*(k-3)=5*(h*(k-5))+10*h by
      rw [show k-3=k-5+2 by omega]; ring] at hh'
    rw [show 2*h*(k-5)=2*(h*(k-5)) by ring]
    omega
  have keep := choose_keep_blocks (a := n-6) (h := h) (r := k-5) 5 (by omega) (by omega) cost
  have mono := Nat.choose_le_choose (k-5) (show n-6-5*h ≤ b by dsimp [b]; omega)
  have ratio := adjacent_ratio (b := b) (s := k-5) (q := 320) (by dsimp [b]; omega)
  rw [show k-5+1=k-4 by omega] at ratio
  change _ ≤ 32*_ at keep
  change 10*(n-6).choose (k-5) ≤ b.choose (k-4)
  omega

/-- Lemma 8.1 for competitive families through n = 2k². The proof uses
a fixed rank cut in the smaller range and the u=5 cut in the quadratic range. -/
theorem medium_near_core {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n) (hmax : n ≤ 2*k^2)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (hb : 2*c.family.card ≤ 2*F.card + referenceTail (n-1-k) k) :
    ∃ x, 10*(away F x).card ≤ (n-1-k).choose (k-4) := by
  have six := c.gt_six_layers hk hn hmax
  let v := n-1-k
  have boundT : referenceTail v k ≤ v.choose (k-3) :=
    (Nat.sub_le _ _).trans (Nat.choose_le_choose _ (Nat.sub_le v 1))
  have lift₁ := adjacent_ratio (b := v) (s := k-3) (q := 10) (by dsimp [v]; omega)
  have lift₂ := adjacent_ratio (b := v) (s := k-2) (q := 10) (by dsimp [v]; omega)
  rw [show k-3+1=k-2 by omega] at lift₁
  rw [show k-2+1=k-1 by omega] at lift₂
  have hmonoT := Nat.choose_le_choose (k-1) (show v ≤ n-k by dsimp [v]; omega)
  have monoRank := Nat.choose_le_choose (k-2) (show v ≤ n-1 by dsimp [v]; omega)
  change 2*c.family.card ≤ 2*F.card+referenceTail v k at hb
  by_contra! h
  have noSmall : ¬ F.card ≤ 5*(n-1).choose (k-2) := by omega
  by_cases hn' : 2*n ≤ k^2
  · let b := n-1-k
    let s := 3*((k-4)/4)+1
    obtain ⟨hcut,hgap⟩ := fixed_cut hk hn hn'
    change 100*(b+s).choose s ≤ b.choose (k-4) at hcut
    change 301*(n-k).choose (k-1)+100*(b+s).choose s < 100*(b+s).choose (k-1) at hgap
    have hc : (b+s).choose b = (b+s).choose s := Nat.choose_symm_add
    have div := diversity_dichotomy (a := b+s) (by omega) (by omega) (by dsimp [b]; omega)
      (by dsimp [b,s]; omega) F hs hi (by
        intro x; change (b+s).choose b ≤ _; rw [hc]; have hh := h x; change b.choose (k-4) < _ at hh; omega)
    have H := div.resolve_right noSmall
    change F.card + (b+s).choose (k-1) ≤ _ + (b+s).choose b at H
    rw [hc] at H
    have hl := c.lower_bound_three_blocks (by omega)
    omega
  · have cut := moderate_cut hk (by omega : k^2 ≤ 2*n)
    have hc : (n-6).choose (n-1-k) = (n-6).choose (k-5) := Nat.choose_symm_of_eq_add (by omega)
    have div := diversity_dichotomy (a := n-6) (by omega) (by omega) (by omega) (by omega) F hs hi (by
      intro x; rw [hc]; have := h x; omega)
    have H := div.resolve_right noSmall
    rw [hc] at H
    have drop := choose_drop (n-1) 5 (k-1) (by omega) (by omega)
    rw [show n-1-5=n-6 by omega,show k-1-1=k-2 by omega] at drop
    have term := Nat.choose_le_choose (k-2) (Nat.sub_le (n-1) 1)
    have sym : (n-3).choose (n-1-k) = (n-3).choose (k-2) := Nat.choose_symm_of_eq_add (by omega)
    have hcut := Nat.choose_le_choose (n-1-k) (by omega : n-6 ≤ n-3)
    rw [hc,sym] at hcut
    have hmono := Nat.choose_le_choose (k-2) (by omega : n-3 ≤ n-1)
    have extra := adjacent_ratio (b := n-3) (s := k-3) (q := 2) (by omega)
    rw [show k-3+1=k-2 by omega] at extra
    have lowRank := Nat.choose_le_choose (k-5) (show n-6 ≤ n-3 by omega)
    have r₁ := adjacent_ratio (b := n-3) (s := k-5) (q := 1) (by omega)
    have r₂ := adjacent_ratio (b := n-3) (s := k-4) (q := 1) (by omega)
    rw [show k-5+1=k-4 by omega] at r₁
    rw [show k-4+1=k-3 by omega] at r₂
    omega

theorem medium_competitive_core {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n) (hmax : n ≤ 2*k^2)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (hb : c.family.card ≤ F.card) :
    ∃ x, 10*(away F x).card ≤ (n-1-k).choose (k-4) :=
  medium_near_core hk hn hmax c F hs hi (by omega)

end Tau4Covering
