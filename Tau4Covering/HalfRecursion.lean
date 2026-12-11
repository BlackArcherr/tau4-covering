module

public import Tau4Covering.HalfDeficits
public import Tau4Covering.HigherCover
import Mathlib.Tactic.Ring

/-! # The two consecutive possible core sizes at n = 2k + 1 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- On a strictly smaller ground the incidence average is strictly below half.
Erasing the chosen point preserves that strict inequality at each later step. -/
theorem half_core_lower (V : Finset α) {k t : ℕ} (ht : 3≤t) (room : V.card≤2*k)
    (F : Family α) (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (cov : CoverAtLeast F t) :
    2^t ≤ F.card+2 ∧ (V.card<2*k → 2^t ≤ F.card+1) := by
  induction t, ht using Nat.le_induction generalizing V F with
  | base =>
    obtain ⟨five,ineq⟩ := support_three_cover V F sub size hi cov
    obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0<F.card)
    have rk := card_le_card (sub A hA)
    rw [size hA] at rk
    have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hi hA hA))
    rw [inter_self,size hA] at pos
    constructor
    · by_contra! h
      have := ineq.trans (Nat.mul_le_mul_right _ (show F.card≤5 by omega))
      omega
    · intro lt
      by_contra! h
      have := ineq.trans (Nat.mul_le_mul_right _ (show F.card≤6 by omega))
      omega
  | succ t ht ih =>
    have five := at_least_five hi (fun D h => le_trans (by omega : 3≤t+1) (cov D h))
    obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0<F.card)
    have rk := card_le_card (sub A hA)
    rw [size hA] at rk
    obtain ⟨a,ha,_⟩ := not_disjoint_iff.mp (hi hA hA)
    have hv : V.Nonempty := ⟨a,sub A hA ha⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image V (fun y => (away F y).card) hv
    have h := sum_le_sum (f := fun _ => (away F x).card) (g := fun y => (away F y).card) hmin
    rw [sum_const_nat (fun _ _ => rfl),sum_away_card V F sub size] at h
    have inner : (V.erase x).card < 2*k := by rw [card_erase_of_mem hx]; have := card_pos.mpr hv; omega
    have low := (ih (V.erase x) inner.le (away F x)
      (fun B h => subset_erase.mpr ⟨sub B (mem_away.mp h).1,(mem_away.mp h).2⟩)
      (fun _ h => size (mem_away.mp h).1) (fun _ h _ g => hi (mem_away.mp h).1 (mem_away.mp g).1)
      (coverAtLeast_away cov)).2 inner
    have twice : V.card*(2*(away F x).card) ≤ (2*(V.card-k))*F.card := by
      rw [Nat.mul_left_comm, Nat.mul_assoc 2, Nat.mul_comm (V.card-k)]
      exact Nat.mul_le_mul_left 2 h
    rw [pow_succ]
    constructor
    · have h' := Nat.le_of_mul_le_mul_left (twice.trans
        (Nat.mul_le_mul_right F.card (show 2*(V.card-k)≤V.card by omega))) (card_pos.mpr hv)
      omega
    · intro small
      have h' := twice.trans_lt (Nat.mul_lt_mul_of_pos_right (show 2*(V.card-k)<V.card by omega)
        (show 0<F.card by omega))
      have strict := Nat.lt_of_mul_lt_mul_left h'
      omega

theorem half_outside_lower {n k t : ℕ} (ht : 3≤t) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k (t+1) F) (x : Fin n) :
    2^t-2 ≤ (away F x).card := by
  have b := half_core_lower (univ.erase x) ht (k := k) (by simp [card_erase_of_mem,hn]) (away F x)
    (fun A h => subset_erase.mpr ⟨subset_univ A,(mem_away.mp h).2⟩)
    (fun _ h => hf.1 (mem_away.mp h).1) (fun _ h _ g => hf.2.1 (mem_away.mp h).1 (mem_away.mp g).1)
    (coverAtLeast_away hf.2.2)
  omega

private theorem deficit_mono {q m k : ℕ} (lo : q≤m) (hi : m≤k) :
    q*(k-1)+m.choose 2 ≤ m*(k-1)+q.choose 2 := by
  induction m,lo using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have step := ih (by omega)
    rw [Nat.choose_succ_succ m 1,Nat.choose_one_right,Nat.succ_mul,show Nat.succ 1 = 2 from rfl]
    omega

/-- A diversity threshold gives a uniform loss even when the core has more than k edges. -/
theorem half_diversity_deficit {n k q : ℕ} (hk : 4≤k) (hq : q+2≤k) (hn : n=2*k+1)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (low : ∀ y, q≤(away F y).card) :
    F.card+q*(k-1) ≤ (2*k).choose (k-1)+q.choose 2 := by
  by_cases large : ∀ y, k+1≤(away F y).card
  · have a : n-(k-1)-1=k+1 := by omega
    have h := frankl_kupavskii_zakharov (u := k-1) (by omega) (by omega) (by omega) F sz hi
      (by rw [a,show k-(k-1)=1 by omega,Nat.choose_one_right]; exact large)
    rw [a,show k-(k-1)=1 by omega,Nat.choose_one_right,show n-1=2*k by omega,
      Nat.choose_symm_of_eq_add (b := 2) (by omega : k+1=k-1+2)] at h
    have mono := deficit_mono (m := k-2) (k := k) (by omega : q≤k-2) (by omega)
    have step : (k-2)*(k-1)+(k+1) ≤ (k+1).choose 2 + (k-2).choose 2 := by
      have double (b : ℕ) : 2*b.choose 2=b*(b-1) := by
        simpa [Nat.choose_one_right,Nat.mul_comm] using Nat.choose_succ_right_eq b 1
      apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
      rw [Nat.mul_add 2 ((k+1).choose 2),double,double]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [show 4+j-2=2+j by omega,show 4+j-1=3+j by omega,
        show 2+j-1=1+j by omega, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  push Not at large
  obtain ⟨x,hx⟩ := large
  let M := away F x
  let V := (univ : Finset (Fin n)).erase x
  have hv : V.card=2*k := by simp [V,card_erase_of_mem,hn]
  have miss := half_core_union_bound M (by omega) hv (fun _ h => sz (mem_away.mp h).1)
    (fun A h => subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩)
  have bound := card_le_card (subset_star_away (x := x) (V := univ) (r := k-1) (fun _ _ => subset_univ _)
    (by rwa [show k-1+1=k by omega]) hi)
  rw [card_star _ _ _ _ (fun A h => (mem_away.mp h).2)] at bound
  change F.card ≤ M.card+(coversOf V (k-1) M).card at bound
  have total := covers_add_misses V (k-1) M
  rw [hv] at total
  have h := deficit_mono (m:=M.card) (k:=k) (low x) (by dsimp [M]; omega)
  rw [Nat.mul_sub M.card,Nat.mul_one] at h
  have := Nat.le_mul_of_pos_right M.card (show 0<k by omega)
  omega

theorem higher_half_upper {n k t : ℕ} (ht : 3≤t) (hk : 2^t≤k) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k (t+1) F) :
    let q := 2^t-2
    F.card+q*(k-1) ≤ (2*k).choose (k-1)+q.choose 2 := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) ht
  exact half_diversity_deficit (by omega) (by omega) hn F hf.1 hf.2.1 (half_outside_lower ht hn F hf)

/-- The near-maximum conclusion only needs a size threshold. Divisibility is
used for the projective example, not in this implication. -/
theorem higher_half_near {n k t : ℕ} (ht : 3≤t) (hk : 2^t+2≤k)
    (gap : (2^t).choose 2+2≤k) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k (t+1) F)
    (near : (2*k).choose (k-1) ≤ F.card+(2^t-1)*(k-1))
    (x : Fin n) (min : ∀ y, (away F x).card≤(away F y).card) :
    2^t-2 ≤ (away F x).card ∧ (away F x).card ≤ 2^t-1 := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) ht
  refine ⟨half_outside_lower ht hn F hf x,?_⟩
  by_contra! h
  have b := half_diversity_deficit (by omega) hk hn F hf.1 hf.2.1
    (fun y => le_trans (by omega : 2^t≤(away F x).card) (min y))
  have eq := Nat.succ_mul (2^t-1) (k-1)
  rw [show Nat.succ ((2:ℕ)^t-1)=2^t by omega] at eq
  omega

theorem higher_half_maximizer {n k t : ℕ} (ht : 3≤t) (hk : 2^t+2≤k)
    (gap : (2^t).choose 2+2≤k) (div : 2^(t-1) ∣ k) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k (t+1) F)
    (best : ∀ G, HalfAdmissible n k (t+1) G → G.card≤F.card)
    (x : Fin n) (min : ∀ y, (away F x).card≤(away F y).card) :
    2^t-2 ≤ (away F x).card ∧ (away F x).card ≤ 2^t-1 := by
  obtain ⟨G,sz,i,c,e⟩ := projective_family ht (by omega) div hn
  have := best G ⟨sz,i,c⟩
  exact higher_half_near ht hk gap hn F hf (by omega) x min

theorem tau_five_improved {n k : ℕ} (hk : 16≤k) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k 5 F) :
    F.card+14*(k-1) ≤ (2*k).choose (k-1)+91 :=
  higher_half_upper (t:=4) (by decide) hk hn F hf

theorem tau_five_two_sizes {n k : ℕ} (hk : 122≤k) (div : 8 ∣ k) (hn : n=2*k+1)
    (F : Family (Fin n)) (hf : HalfAdmissible n k 5 F)
    (best : ∀ G, HalfAdmissible n k 5 G → G.card≤F.card)
    (x : Fin n) (min : ∀ y, (away F x).card≤(away F y).card) :
    14 ≤ (away F x).card ∧ (away F x).card ≤ 15 :=
  higher_half_maximizer (t:=4) (by decide) (by omega) hk div hn F hf best x min

end Tau4Covering
