module

public import Tau4Covering.HalfRecursion

/-! # Equality in the exponential bound forces regularity -/

@[expose] public section
namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- At the lower of the two possible core sizes every point is used,
and exactly half of the edges avoid each point. -/
theorem half_core_regular (V : Finset α) {k t : ℕ} (ht : 3≤t) (room : V.card≤2*k)
    (F : Family α) (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (cov : CoverAtLeast F t)
    (eq : F.card=2^t-2) :
    V.card=2*k ∧ F.biUnion id=V ∧ ∀ x ∈ V, 2*(away F x).card=F.card := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) ht
  have full : V.card=2*k := by
    have := (half_core_lower V ht room F sub size hi cov).2
    omega
  have lower (x) (hx : x ∈ V) : F.card ≤ 2*(away F x).card := by
    rcases ht.eq_or_lt with e|e
    · subst t
      have := three_away_of_intersecting hi cov x
      omega
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤t)
      have small : (V.erase x).card<2*k := by
        have := card_pos.mpr (show V.Nonempty from ⟨x,hx⟩)
        rw [card_erase_of_mem hx]; omega
      have h := (half_core_lower (V.erase x) (t:=3+j) (by omega) small.le (away F x)
        (fun A h => subset_erase.mpr ⟨sub A (mem_away.mp h).1,(mem_away.mp h).2⟩)
        (fun _ h => size (mem_away.mp h).1)
        (fun _ h _ g => hi (mem_away.mp h).1 (mem_away.mp g).1)
        (coverAtLeast_away (show CoverAtLeast F (3+j+1) by rwa [show 3+j+1=4+j by omega]))).2 small
      rw [show 4+j=3+j+1 by omega,pow_succ] at eq
      omega
  have equal (x) (hx : x ∈ V) : 2*(away F x).card=F.card := by
    by_contra ne
    have h := sum_lt_sum lower ⟨x,hx,lt_of_le_of_ne (lower x hx) (Ne.symm ne)⟩
    rw [sum_const_nat (fun _ _ => rfl),← mul_sum,sum_away_card V F sub size,full,
      show 2*k-k=k by omega] at h
    exact (lt_irrefl _ (show 2*k*F.card < 2*k*F.card by simpa only [Nat.mul_assoc,Nat.mul_comm,
      Nat.mul_left_comm] using h))
  refine ⟨full,?_,equal⟩
  ext x
  constructor
  · intro hx
    obtain ⟨A,hA,h⟩ := mem_biUnion.mp hx
    exact sub A hA h
  · intro hx
    by_contra no
    have all : away F x=F := by
      ext A
      exact mem_away.trans ⟨fun h => h.1,fun h => ⟨h,fun ha => no (mem_biUnion.mpr ⟨A,h,ha⟩)⟩⟩
    have h := equal x hx
    rw [all] at h
    omega

end Tau4Covering
