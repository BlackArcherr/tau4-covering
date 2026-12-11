module

public import Tau4Covering.HigherCover
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # The obstruction to cyclic symmetry on thirteen edge indices (Appendix Д.5) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

def shifted (B : Finset (ZMod 13)) (d : ZMod 13) := B.image (·+d)

private theorem shift_mem (B : Finset (ZMod 13)) (x d : ZMod 13) : x ∈ shifted B d ↔ x-d ∈ B := by
  constructor
  · intro h; obtain ⟨z,hz,rfl⟩ := mem_image.mp h; simpa using hz
  · intro h; exact mem_image.mpr ⟨x-d,h,sub_add_cancel ..⟩

theorem cyclic_pair_count (B : Finset (ZMod 13)) :
    ∑ d : ZMod 13,(B ∩ shifted B d).card=B.card^2 := by
  have row (d : ZMod 13) : (B ∩ shifted B d).card=∑ x ∈ B, if x-d ∈ B then 1 else 0 := by
    simp only [sum_boole,Nat.cast_id]
    congr 1; ext x; simp [shift_mem]
  have col (x : ZMod 13) : (∑ d : ZMod 13, if x-d ∈ B then 1 else 0)=B.card := by
    simp only [sum_boole,Nat.cast_id]
    have eq : univ.filter (fun d => x-d ∈ B)=B.image (fun z => x-z) := by
      ext d; simp only [mem_filter,mem_univ,true_and,mem_image]
      constructor
      · intro h; exact ⟨x-d,h,sub_sub_cancel ..⟩
      · rintro ⟨b,hb,rfl⟩; simpa using hb
    rw [eq,card_image_of_injective]; exact fun a b he => sub_right_inj.mp he
  simp_rw [row]; rw [sum_comm]
  simp only [col,sum_const_nat (fun _ _ => rfl),pow_two]

theorem cyclic_thirteen_small (B : Finset (ZMod 13)) (small : B.card≤6) :
    ∃ d : ZMod 13, d≠0 ∧ (B ∩ shifted B d).card<3 := by
  by_contra! h
  have total := cyclic_pair_count B
  have base : shifted B 0=B := by simp [shifted]
  have cut := sum_erase_add (univ : Finset (ZMod 13)) (fun d => (B ∩ shifted B d).card) (mem_univ 0)
  rw [base,inter_self,total] at cut
  have count := sum_le_sum (s := (univ : Finset (ZMod 13)).erase 0) (fun d hd => h d (mem_erase.mp hd).1)
  rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at count
  have sq := Nat.mul_le_mul_right B.card small
  have sq' := Nat.mul_le_mul_left 5 small
  rw [pow_two] at cut
  omega

/-- No cyclic collection of positive-weight column types meets the three
conditions in Д.5 for thirteen core edges on at most 2k points. -/
theorem no_cyclic_thirteen {k : ℕ} (hk : 0<k) (C : Family (ZMod 13)) (w : Finset (ZMod 13) → ℕ)
    (room : (∑ B ∈ C,w B)≤2*k) (_weights : ∀ B ∈ C,0<w B)
    (uniform : ∀ i : ZMod 13, (∑ B ∈ C, if i ∉ B then w B else 0)=k)
    (cyclic : ∀ B ∈ C, ∀ d : ZMod 13, shifted B d ∈ C)
    (triple : ∀ A ∈ C, ∀ B ∈ C, ∀ D ∈ C, (A ∩ B ∩ D).Nonempty)
    (noTwo : CoverAtLeast C 3) : False := by
  let W := ∑ B ∈ C,w B
  have col (B : Finset (ZMod 13)) : (∑ i : ZMod 13, if i ∉ B then w B else 0)=(13-B.card)*w B := by
    rw [← sum_filter,sum_const_nat (fun _ _ => rfl)]
    have eq : univ.filter (fun i => i ∉ B)=univ \ B := by ext; simp
    rw [eq,card_sdiff_of_subset (subset_univ B),card_univ,ZMod.card]
  have total : (∑ B ∈ C,(13-B.card)*w B)=13*k := by
    simp_rw [← col]; rw [sum_comm]
    rw [sum_const_nat (fun i _ => uniform i),card_univ,ZMod.card]
  obtain ⟨B,hB,small⟩ : ∃ B ∈ C,B.card≤6 := by
    by_contra! h
    have est := sum_le_sum (s := C) (fun B hB => Nat.mul_le_mul_right (w B) (show 13-B.card≤6 by have := h B hB; omega))
    rw [total,← mul_sum] at est
    omega
  obtain ⟨d,_,low⟩ := cyclic_thirteen_small B small
  have cover : Covers C (B ∩ shifted B d) := by
    intro D hD; obtain ⟨i,hi⟩ := triple B hB _ (cyclic B hB d) D hD
    exact ⟨i,(mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  have high := noTwo _ cover
  omega

end Tau4Covering
