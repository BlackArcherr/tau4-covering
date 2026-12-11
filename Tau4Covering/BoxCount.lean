module

public import Tau4Covering.TransversalBound
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Counts for disjoint blocks and first-point sums -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- The box sum ν: the number of r-sets on v points hitting disjoint blocks of
the listed sizes whenever their total size is at most v. The indices in this
recursion count points skipped before the first hit in a block. -/
def boxCount (v r : ℕ) : List ℕ → ℕ
  | [] => v.choose r
  | m :: ms => match r with
    | 0 => 0
    | s+1 => ∑ j ∈ range m, boxCount (v-(j+1)) s ms

@[simp] theorem box_nil (v r : ℕ) : boxCount v r [] = v.choose r := by rw [boxCount]
@[simp] theorem box_zero_cons (v m : ℕ) (ms : List ℕ) : boxCount v 0 (m::ms) = 0 := by rw [boxCount]
theorem box_succ (v r m : ℕ) (ms : List ℕ) :
    boxCount v (r+1) (m::ms) = ∑ j ∈ range m, boxCount (v-(j+1)) r ms := by rw [boxCount]

variable {α : Type*} [DecidableEq α]

private theorem prefix_sum_count (V : Finset α) (xs : List α) (f : ℕ → ℕ)
    (hn : xs.Nodup) (hs : xs.toFinset ⊆ V) :
    ((prefixComplements V xs).map (fun S => f S.card)).sum =
      ∑ j ∈ range xs.length, f (V.card-(j+1)) := by
  induction xs generalizing V with
  | nil => simp [prefixComplements]
  | cons a xs ih =>
    have ha : a ∈ V := hs (by simp)
    have hsub : xs.toFinset ⊆ V.erase a := subset_erase.mpr
      ⟨(by intro x hx; exact hs (by simpa using Or.inr hx : x ∈ (a :: xs).toFinset)),
        by simpa using (List.nodup_cons.mp hn).1⟩
    simp only [prefixComplements,List.map_cons,List.sum_cons,List.length_cons]
    rw [ih _ (List.nodup_cons.mp hn).2 hsub,card_erase_of_mem ha,Finset.sum_range_succ']
    simp only [Nat.zero_add]
    rw [Nat.add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    congr 1; omega

private theorem prefix_contains {V S B : Finset α} {xs : List α} (h : S ∈ prefixComplements V xs)
    (hb : B ⊆ V) (hd : Disjoint xs.toFinset B) : B ⊆ S := by
  induction xs generalizing V with
  | nil => simp [prefixComplements] at h
  | cons x xs ih =>
    have h₀ : B ⊆ V.erase x := subset_erase.mpr ⟨hb,disjoint_left.mp hd (by simp)⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact h₀
    · exact ih h h₀ (hd.mono_left (by simp))

/-- The recursive box sum agrees with the actual number of transversals. -/
theorem card_disjoint_blocks (V : Finset α) (blocks : List (Finset α)) (r : ℕ)
    (hv : ∀ B ∈ blocks, B ⊆ V) (hd : blocks.Pairwise Disjoint) :
    (coversOf V r blocks.toFinset).card = boxCount V.card r (blocks.map Finset.card) := by
  induction blocks generalizing r V with
  | nil =>
    have hh : coversOf V r (∅ : Family α) = V.powersetCard r := by ext; simp [Covers]
    simp [hh]
  | cons B Bs ih =>
    obtain ⟨dis,rest⟩ := List.pairwise_cons.mp hd
    have hB := hv B (.head ..)
    cases r with
    | zero =>
      have he : coversOf V 0 (B::Bs).toFinset = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro A h
        obtain ⟨_,hc,hh⟩ := mem_coversOf.mp h
        obtain ⟨a,ha,_⟩ := hh B (by simp)
        simp [card_eq_zero.mp hc] at ha
      rw [he]; simp
    | succ r =>
      have eq := firstPointRule V B.toList Bs.toFinset r (nodup_toList _) (by simpa using hB)
        (by simpa using dis)
      rw [toList_toFinset] at eq
      simp only [List.toFinset_cons,List.map_cons,eq,box_succ]
      change ((prefixComplements V B.toList).map _).sum = _
      have hfun (S) (hs : S ∈ prefixComplements V B.toList) :
          (coversOf S r Bs.toFinset).card = boxCount S.card r (Bs.map Finset.card) :=
        ih S r (fun E he => prefix_contains hs (hv E (.tail B he)) (by simpa using dis E he)) rest
      rw [List.map_congr_left hfun]
      simpa using prefix_sum_count V B.toList (fun v => boxCount v r (Bs.map Finset.card))
        (nodup_toList _) (by simpa using hB)

theorem box_mono_ground {v w : ℕ} (h : v ≤ w) (r : ℕ) (ms : List ℕ) :
    boxCount v r ms ≤ boxCount w r ms := by
  induction ms generalizing v w r with
  | nil => simpa using Nat.choose_le_choose r h
  | cons m ms ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [box_succ,box_succ]
      exact sum_le_sum (fun j _ => ih (Nat.sub_le_sub_right h (j+1)) r)

theorem box_mono_blocks (v r : ℕ) {as bs : List ℕ} (h : List.Forall₂ (· ≤ ·) as bs) :
    boxCount v r as ≤ boxCount v r bs := by
  induction h generalizing v r with
  | nil => exact le_rfl
  | @cons a b as bs hab _ ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [box_succ,box_succ]
      exact (sum_le_sum (fun i _ => ih (v-(i+1)) r)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hab) (by intros; omega))

/-- Realise arbitrary block sizes on a given ground. -/
theorem realize_blocks (V : Finset α) (ms : List ℕ) (h : ms.sum ≤ V.card) :
    ∃ B : List (Finset α), B.map Finset.card = ms ∧ B.Pairwise Disjoint ∧ ∀ E ∈ B, E ⊆ V := by
  induction ms generalizing V with
  | nil => exact ⟨[],by simp⟩
  | cons m ms ih =>
    simp only [List.sum_cons] at h
    obtain ⟨S,hs,hc⟩ := exists_subset_card_eq (s := V) (n := m) (by omega)
    obtain ⟨B,hB,hd,hsub⟩ := ih (V \ S) (by rw [card_sdiff_of_subset hs,hc]; omega)
    refine ⟨S::B,by simp [hc,hB],List.pairwise_cons.mpr ⟨fun E he => disjoint_sdiff.mono_right (hsub E he),hd⟩,?_⟩
    intro E hE
    rcases List.mem_cons.mp hE with rfl | hh
    · exact hs
    · exact (hsub E hh).trans sdiff_subset

theorem box_perm {as bs : List ℕ} (h : as.Perm bs) (r v : ℕ) :
    boxCount v r as = boxCount v r bs := by
  induction h generalizing r v with
  | nil => rfl
  | cons m _ ih =>
    cases r with
    | zero => simp
    | succ r => simp only [box_succ]; exact sum_congr rfl (fun j _ => ih _ _)
  | swap a b xs =>
    cases r with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simp [box_succ]
      | succ r =>
        simp only [box_succ]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro i _
        congr 1; omega
  | trans _ _ ih₁ ih₂ => exact (ih₁ ..).trans (ih₂ ..)

/-- Count transversals using exactly one point in each prescribed block. -/
theorem box_lower_product (ms : List ℕ) (v r : ℕ) (hr : ms.length ≤ r) :
    ms.prod * (v-ms.sum).choose (r-ms.length) ≤ boxCount v r ms := by
  induction ms generalizing v r with
  | nil => simp
  | cons a ms ih =>
    cases r with
    | zero => simp at hr
    | succ r =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hr
      rw [box_succ]
      simp only [List.prod_cons,List.sum_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
      rw [Nat.mul_assoc]
      have h := sum_le_sum (s := range a) (f := fun _ => ms.prod * (v-(a+ms.sum)).choose (r-ms.length))
        (g := fun j => boxCount (v-(j+1)) r ms) (fun j hj => by
          have hmono := Nat.choose_le_choose (r-ms.length)
            (by have := mem_range.mp hj; omega : v-(a+ms.sum) ≤ v-(j+1)-ms.sum)
          exact (Nat.mul_le_mul_left _ hmono).trans (ih _ _ hr))
      rwa [sum_const_nat (fun _ _ => rfl),card_range] at h

end Tau4Covering
