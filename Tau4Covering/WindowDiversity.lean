module

public import Tau4Covering.WindowFamilies
public import Tau4Covering.Diversity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # The large-diversity case on 2k+1+s points -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private theorem scale_choose {a b : ℕ} (h : 19*a ≤ 10*b) (r : ℕ) (hr : r ≤ a) :
    19^r*a.choose r ≤ 10^r*b.choose r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    have hstep : 19*(a-r) ≤ 10*(b-r) := by omega
    have H := Nat.mul_le_mul prev hstep
    have ea := Nat.choose_succ_right_eq a r
    have eb := Nat.choose_succ_right_eq b r
    apply Nat.le_of_mul_le_mul_right (c := r+1) _ (by omega)
    calc
      _ = (19^r*a.choose r)*(19*(a-r)) := by rw [pow_succ,Nat.mul_assoc (19^r*19),ea]; ring
      _ ≤ _ := H
      _ = _ := by rw [pow_succ,Nat.mul_assoc (10^r*10),eb]; ring

private theorem scale_vs_quadratic {k : ℕ} (hk : 18 ≤ k) :
    10^(k-1)*(50*k^2) < 19^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-1=(k-1)+1 by omega,pow_succ,pow_succ]
    have poly : 10*(50*(k+1)^2) ≤ 19*(50*k^2) := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk; ring_nf; omega
    calc _ = 10^(k-1)*(10*(50*(k+1)^2)) := by ring
         _ ≤ _ := Nat.mul_le_mul_left _ poly
         _ = (10^(k-1)*(50*k^2))*19 := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem window_top_gap {k s : ℕ} (hk : 10*s+13 ≤ k) :
    (2*k+1+s)*(k+s)*20*(k+s).choose (k-1) < (2*k+s-1).choose (k-1) := by
  by_cases large : 18 ≤ k
  · have num := scale_vs_quadratic large
    have den := scale_choose (a := k+s) (b := 2*k+s-1) (by omega) (k-1) (by omega)
    have pos := Nat.choose_pos (by omega : k-1 ≤ k+s)
    have coef : (2*k+1+s)*(k+s)*20 ≤ 50*k^2 := by
      have m := Nat.mul_le_mul (by omega : 10*(2*k+1+s) ≤ 22*k) (by omega : 10*(k+s) ≤ 11*k)
      rw [show 10*(2*k+1+s)*(10*(k+s))=100*((2*k+1+s)*(k+s)) by ring,
        show 22*k*(11*k)=242*k^2 by ring] at m
      omega
    have w := Nat.mul_lt_mul_of_pos_right num pos
    apply Nat.lt_of_mul_lt_mul_left (a := 10^(k-1))
    calc _ ≤ 10^(k-1)*(50*k^2*(k+s).choose (k-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ coef)
         _ = _ := (Nat.mul_assoc ..).symm
         _ < _ := w
         _ ≤ _ := den
  · have : s=0 := by omega
    subst s
    have lo : 13 ≤ k := by omega
    have high : k ≤ 17 := by omega
    interval_cases k <;> decide

/-- At a maximum-degree point with at least k+s+1 outside edges, the family
obeys the needed diversity bound or already loses more than twenty layers.
This avoids assuming the general diversity theorem for the lower window. -/
theorem window_large_core {k n s : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (x : Fin n)
    (minimum : ∀ y, (away F x).card ≤ (away F y).card) (large : k+s+1 ≤ (away F x).card) :
    F.card+(k+s+1).choose (k-1) ≤ (n-1).choose (k-1)+(k+s+1) ∨
    F.card+20*(k+s).choose (k-1) < (n-1).choose (k-1) := by
  let V := (univ : Finset (Fin n)).erase x
  let G := away F x
  let L := G.image (V \ ·)
  let d := k+s
  let r := k-1
  let full := (n-2).choose r
  let U := d.choose r
  have hv : V.card=n-1 := by simp [V,card_erase_of_mem]
  have sub (A) (h : A ∈ G) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩
  have size (A) (h : A ∈ G) : A.card=k := sz (mem_away.mp h).1
  have cl : L.card=G.card := complements_size V G sub
  have sl : (L : Set (Finset (Fin n))).Sized d := by
    intro E h; obtain ⟨A,hA,rfl⟩ := mem_image.mp h
    rw [card_sdiff_of_subset (sub A hA),hv,size A hA]; dsimp [d]; omega
  have co : (d+r).choose d = full := by rw [Nat.choose_symm_add]; congr 1; dsimp [d,r]; omega
  have avg := sum_le_sum (s := (univ : Finset (Fin n))) (fun y _ => minimum y)
  rw [sum_const_nat (fun _ _ => rfl),sum_away_card _ F (fun _ _ => subset_univ _) sz,
    card_univ,Fintype.card_fin] at avg
  have ekr := erdos_ko_rado hi sz (by omega)
  have bound := avg.trans (Nat.mul_le_mul_right _ ekr)
  have ratio := Nat.choose_mul_succ_eq (n-2) r
  rw [show n-2+1=n-1 by omega,show n-1-r=n-k by dsimp [r]; omega] at ratio
  change n*G.card ≤ (n-1).choose r*(n-k) at bound
  rw [← ratio,Nat.mul_comm ((n-2).choose r)] at bound
  change n*G.card ≤ (n-1)*full at bound
  have below : G.card ≤ full := Nat.le_of_mul_le_mul_left
    (bound.trans (Nat.mul_le_mul_right _ (by omega : n-1 ≤ n))) (by omega)
  have thresh : (d+1).choose d=d+1 := by rw [Nat.choose_symm_of_eq_add (b := 1) rfl,Nat.choose_one_right]
  obtain low|high := colex_shadow_cases (n := n) (d := d) (r := r) (a := d+1)
    (by dsimp [r]; omega) (by dsimp [d,r]; omega) (by omega) (by dsimp [r]; omega)
    (by dsimp [d,r]; omega) L sl (by rw [thresh,cl]; exact large) (by rwa [cl,co])
  all_goals
    have e : lowerLayer r L=misses V r G := (misses_eq_lowerLayer ..).symm
    have hF := card_le_card (subset_star_away (x := x) (V := univ) (r := r)
      (fun _ _ => subset_univ _) (show (F : Set (Finset (Fin n))).Sized (r+1) by rwa [show r+1=k by dsimp [r]; omega]) hi)
    rw [card_star _ _ _ _ (fun A h => (mem_away.mp h).2)] at hF
    change F.card ≤ G.card+(coversOf V r G).card at hF
    have total := covers_add_misses V r G
    rw [hv] at total
  · left; rw [e,cl,thresh] at low
    change F.card+(d+1).choose r ≤ (n-1).choose r+(d+1)
    omega
  · right; by_contra! h
    change (n-1).choose r ≤ F.card+20*U at h
    rw [e,cl,co] at high
    have cost : (misses V r G).card ≤ G.card+20*U := by omega
    have huge := window_top_gap hk
    rw [show 2*k+1+s=n by omega,show 2*k+s-1=n-2 by omega] at huge
    change n*d*20*U < full at huge
    have mixed := high.trans (Nat.mul_le_mul_left d cost)
    rw [Nat.mul_add] at mixed
    have eq := Nat.add_mul (d-r) r G.card
    rw [show d-r+r=d by dsimp [d,r]; omega] at eq
    have hr : 1 ≤ d-r := by dsimp [d,r]; omega
    have diff : (d-r)*(full-G.card) ≤ d*(20*U) := by rw [Nat.mul_sub]; omega
    have small : full-G.card ≤ d*(20*U) :=
      (Nat.le_mul_of_pos_left _ hr).trans diff
    have eqn := Nat.add_mul (n-1) 1 full
    rw [show n-1+1=n by omega,Nat.one_mul] at eqn
    have big : full ≤ n*(full-G.card) := by rw [Nat.mul_sub]; omega
    have fail := big.trans (Nat.mul_le_mul_left n small)
    rw [show n*(d*(20*U))=n*d*20*U by ring] at fail
    omega

end Tau4Covering
