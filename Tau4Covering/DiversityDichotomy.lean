module

public import Tau4Covering.Diversity

/-! # The truncated diversity inequality needed for a competitive family -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- At sufficiently large ambient-to-rank ratio, an intersecting family with
the specified diversity satisfies the binomial diversity bound or has size at
most five times a (k-2)-layer. The second branch suffices for comparison with
the FOT construction and avoids the full sharp diversity theorem. -/
theorem diversity_dichotomy {n k a : ℕ} (hk : 3 ≤ k) (hn : 6*k ≤ n)
    (hda : n-1-k ≤ a) (ha : a ≤ n-3)
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting)
    (ht : ∀ x, a.choose (n-1-k) ≤ (away F x).card) :
    F.card + a.choose (k-1) ≤ (n-1).choose (k-1) + a.choose (n-1-k) ∨
      F.card ≤ 5*(n-1).choose (k-2) := by
  let d := n-1-k
  let r := k-1
  let H := (n-1).choose (r-1)
  let full := (n-2).choose r
  let starSize := (n-1).choose r
  let J := (n-2).choose (r-1)
  have hc : d+r = n-2 := by dsimp [d,r]; omega
  have hr : 2 ≤ r := by dsimp [r]; omega
  have hd : r ≤ d := by dsimp [r,d]; omega
  have hrk : r-1=k-2 := by dsimp [r]; omega
  have cut : a.choose d ≤ H := (Nat.choose_le_choose d ha).trans
    (by rw [Nat.choose_symm_of_eq_add (n := n-3) (a := d) (b := r-1) (by dsimp [d,r]; omega)]
        exact Nat.choose_le_choose _ (by omega))
  obtain ⟨G,x,hGc,hGs,hGi,hlo,hhi⟩ := bounded_core_representative (by omega) (by omega) F hs hi ht ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  let M := away G x
  let C := M.image (V \ ·)
  have hV : V.card=n-1 := by simp [V,card_erase_of_mem]
  have sub {A} (h : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩
  have ccard : C.card=M.card := complements_size V M (fun _ h => sub h)
  have csize : (C : Set (Finset (Fin n))).Sized d := by
    intro D hD
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
    rw [card_sdiff_of_subset (sub hA),hV,hGs (mem_away.mp hA).1]
  have hstar : starSize = full+J := by
    have hh := Nat.choose_succ_succ' (n-2) (r-1)
    rw [show n-2+1=n-1 by omega,show r-1+1=r by omega] at hh
    exact hh.trans (Nat.add_comm ..)
  have hJ : J ≤ H := Nat.choose_le_choose _ (by omega)
  have hRJ : full*r = J*(d+1) := by
    have hh := Nat.choose_succ_right_eq (n-2) (r-1)
    rwa [show r-1+1=r by omega,show n-2-(r-1)=d+1 by dsimp [d,r]; omega] at hh
  have hH : H ≤ 2*J := by
    have hh := Nat.choose_succ_succ' (n-2) (r-2)
    rw [show n-2+1=n-1 by omega,show r-2+1=r-1 by omega] at hh
    have hl := Nat.choose_le_succ_of_lt_half_left (r := r-2) (n := n-2) (by dsimp [r]; omega)
    rw [show r-2+1=r-1 by omega] at hl
    change H = _ + J at hh
    change _ ≤ J at hl
    omega
  have hfull : 2*H ≤ full := by
    have hr4 : 4*r ≤ d+1 := by dsimp [r,d]; omega
    have h₄ : 4*J ≤ full := by
      apply Nat.le_of_mul_le_mul_right (c := r) _ (by omega)
      rw [hRJ,show 4*J*r=J*(4*r) by ac_rfl]
      exact Nat.mul_le_mul_left _ hr4
    omega
  change M.card ≤ a.choose d+(n-1).choose (k-2) at hhi
  rw [← hrk] at hhi
  change M.card ≤ a.choose d+H at hhi
  have small : M.card ≤ 2*H := by omega
  have hbound : C.card ≤ (d+r).choose d := by
    rw [Nat.choose_symm_add,hc,ccard]; exact small.trans hfull
  have hpr := colex_shadow_cases (n := n) (d := d) (r := r) (a := a) (by omega) hd hda
    (by omega) (by omega) C csize (by rwa [ccard]) hbound
  have hcand := subset_star_away (x := x) (V := univ) (r := r) (fun _ _ => subset_univ _)
    (show (G : Set (Finset (Fin n))).Sized (r+1) by rwa [show r+1=k by dsimp [r]; omega]) hGi
  have hfar := card_le_card hcand
  rw [card_star _ _ _ _ (fun _ h => (mem_away.mp h).2), hGc] at hfar
  change F.card ≤ M.card+(coversOf V r M).card at hfar
  have hall := covers_add_misses V r M
  rw [hV] at hall
  change _ = starSize at hall
  rw [← misses_eq_lowerLayer V r M] at hpr
  rcases hpr with h | h
  · left
    change F.card+a.choose r ≤ starSize+a.choose d
    rw [ccard] at h
    omega
  · right
    rw [Nat.choose_symm_add,hc,ccard] at h
    change r*M.card+(d-r)*full ≤ d*(misses V r M).card at h
    have hmul := Nat.mul_le_mul_left d hfar
    rw [Nat.mul_add] at hmul
    have htot := congrArg (fun t : ℕ => d*t) hall
    change d*((coversOf V r M).card+(misses V r M).card) = d*starSize at htot
    rw [hstar,Nat.mul_add,Nat.mul_add] at htot
    have hf := Nat.add_mul (d-r) r full
    rw [show d-r+r=d by omega, Nat.mul_comm r full, hRJ] at hf
    have jbound : J*(d+1) ≤ d*(2*H) := by
      calc
        _ ≤ H*(2*d) := Nat.mul_le_mul hJ (by omega)
        _ = _ := by ac_rfl
    have m2 := Nat.mul_le_mul_left d small
    have j2 := Nat.mul_le_mul_left d hJ
    rw [← hrk]
    change F.card ≤ 5*H
    apply Nat.le_of_mul_le_mul_left (c := d) _ (by omega)
    rw [show d*(5*H)=5*(d*H) by ac_rfl,show d*(2*H)=2*(d*H) by ac_rfl] at *
    omega

end Tau4Covering
