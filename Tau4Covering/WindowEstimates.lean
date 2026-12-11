module

public import Tau4Covering.WindowDiversity
import Mathlib.Tactic.Ring

/-! # Exact integer margins for the lower window and its stability bound -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

theorem close_pairs_even (F : Family α) {k : ℕ} (size : (F : Set (Finset α)).Sized k) (δ : ℕ) :
    ∃ e, closePairs F δ = 2*e := by
  induction F using Finset.induction_on with
  | empty => exact ⟨0,by simp [closePairs]⟩
  | @insert A F ha ih =>
    have sz : (F : Set (Finset α)).Sized k := fun _ h => size (mem_insert_of_mem h)
    obtain ⟨e,he⟩ := ih sz
    let N := F.filter (fun B => distance B A ≤ δ)
    refine ⟨e+N.card,?_⟩
    have row (B) (hb : B ∈ F) : (((insert A F).erase B).filter (fun C => distance C B ≤ δ)).card =
        (if distance B A ≤ δ then 1 else 0)+((F.erase B).filter (fun C => distance C B ≤ δ)).card := by
      have sym := distance_symm ((size (mem_insert_self ..)).trans (sz hb).symm)
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hb ha).symm,filter_insert]
      by_cases h : distance B A ≤ δ
      · simp [sym,h,card_insert_of_notMem (show A ∉ (F.erase B).filter (fun C => distance C B ≤ δ) by
          intro h; exact ha (mem_erase.mp (mem_filter.mp h).1).2),Nat.add_comm]
      · simp [sym,h]
    unfold closePairs at he ⊢
    rw [sum_insert ha,erase_insert ha,sum_congr rfl row,sum_add_distrib,← sum_filter,
      sum_const_nat (fun _ _ => rfl),Nat.mul_one,he]
    change N.card+(N.card+2*e)=2*(e+N.card)
    omega

theorem close_pairs_total (F : Family α) (δ : ℕ) : closePairs F δ ≤ F.card*(F.card-1) := by
  unfold closePairs
  calc _ ≤ ∑ B ∈ F, (F.card-1) := sum_le_sum (fun B h => (card_le_card (filter_subset ..)).trans_eq (card_erase_of_mem h))
       _ = _ := sum_const_nat (fun _ _ => rfl)

/-- When s=0 the loss margin at m=7 is the smaller endpoint of the concave
bound. This integer form retains the half unit. -/
theorem window_zero_margin {m k L e : ℕ} (hm : 7 ≤ m) (hk : m ≤ k)
    (bon : 2*m*k ≤ 2*L+e)
    (pairs : 3*m*k+e*(k-2) ≤ m*(m-1)*(k-1)) :
    2*m+14*k ≤ 2*L+35 := by
  have num : m*(m-1)*(k-1) + (2*m+14*k)*(k-2) ≤
      3*m*k + (2*m*k+35)*(k-2) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 7+j-1=6+j by omega,show 7+j+l-1=6+j+l by omega,show 7+j+l-2=5+j+l by omega]
    ring_nf; omega
  have scaled := Nat.mul_le_mul_right (k-2) bon
  rw [Nat.add_mul] at scaled num
  apply Nat.le_of_mul_le_mul_right (c := k-2) _ (by omega)
  simp only [Nat.add_mul] at num ⊢
  omega

/-- U and U₁ satisfy a rational identity and both stability candidates
exceed 6s+7 for s≥1. -/
theorem window_layers {k s : ℕ} (hk : 10*s+13 ≤ k) (hs : 1 ≤ s) :
    let b := k+s
    let U := b.choose (k-1)
    let P := (b-1).choose (k-1)
    b*P=(s+1)*U ∧ b-1+11*P ≤ U ∧ (s+2)*(6*s+7) < U := by
  let b := k+s
  let U := b.choose (k-1)
  let P := (b-1).choose (k-1)
  have rat := Nat.choose_mul_succ_eq (b-1) (k-1)
  rw [show b-1+1=b by dsimp [b]; omega,show b-(k-1)=s+1 by dsimp [b]; omega] at rat
  have e : b*P=(s+1)*U := by simpa [U,P,Nat.mul_comm] using rat
  have smax : s+1 ≤ b/2 := by dsimp [b]; omega
  have inc (i : ℕ) (h : i+2 ≤ s+1) : b.choose 2 ≤ b.choose (i+2) := by
    induction i with
    | zero => simp
    | succ i ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have bound := inc (s-1) (by omega)
  rw [show s-1+2=s+1 by omega, Nat.choose_symm_of_eq_add (n := b) (a := s+1) (b := k-1) (by dsimp [b]; omega)] at bound
  have exact2 : 2*b.choose 2 = b*(b-1) := by
    have id := Nat.choose_succ_right_eq b 1
    simpa [Nat.choose_one_right,Nat.mul_comm] using id
  have scale := (Nat.mul_le_mul_left 2 bound)
  rw [exact2] at scale
  change b*(b-1) ≤ 2*U at scale
  have base : (s+2)*(6*s+7)*2 < b*(b-1) := by
    have low : 11*s+13 ≤ b := by dsimp [b]; omega
    obtain ⟨j,eq⟩ := Nat.exists_eq_add_of_le low
    rw [eq,show 11*s+13+j-1=11*s+12+j by omega]; ring_nf; omega
  refine ⟨e,?_,by change _ < U; omega⟩
  apply Nat.le_of_mul_le_mul_left (c := b) _ (by dsimp [b]; omega)
  have hroom : 2+11*(s+1) ≤ b := by dsimp [b]; omega
  have slack := Nat.mul_le_mul_right U hroom
  rw [Nat.add_mul] at slack
  change b*(b-1+11*P) ≤ b*U
  rw [Nat.mul_add,show b*(11*P)=11*((s+1)*U) by rw [← e]; ring]
  rw [Nat.mul_assoc 11] at slack
  omega

/-- The factor 10/99 controls the close-pair overlap after rescaling. -/
theorem scaled_pairs {k s m U P e : ℕ} (hk : 10*s+13 ≤ k) (hm : 7 ≤ m)
    (rat : (k+s)*P=(s+1)*U)
    (pairs : 3*m*k+e*(k-s-2) ≤ m*(m-1)*(k-1)) :
    99*(e*P) ≤ 10*(m*(m-4))*U := by
  have p : e*(k-s-2) ≤ m*(m-4)*k := by
    have ex : m*(m-1)*(k-1) ≤ 3*m*k+m*(m-4)*k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show 7+j-1=6+j by omega,show 7+j-4=3+j by omega]
      exact (Nat.mul_le_mul_left _ (Nat.sub_le k 1)).trans_eq (by ring)
    omega
  have factor : 99*k*(s+1) ≤ 10*(k-s-2)*(k+s) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 10*s+13+j-s-2=9*s+11+j by omega]; ring_nf; omega
  apply Nat.le_of_mul_le_mul_right (c := (k+s)*(k-s-2)) _ (Nat.mul_pos (by omega) (by omega))
  calc _ = 99*(e*(k-s-2))*((k+s)*P) := by ring
       _ ≤ 99*(m*(m-4)*k)*((k+s)*P) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ p)
       _ = (99*k*(s+1))*(m*(m-4)*U) := by rw [rat]; ring
       _ ≤ (10*(k-s-2)*(k+s))*(m*(m-4)*U) := Nat.mul_le_mul_right _ factor
       _ = _ := by ring

end Tau4Covering
