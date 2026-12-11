module

public import Tau4Covering.LongCounts
public import Tau4Covering.Loss
import Mathlib.Tactic.Ring

/-! # Binomial estimates for comparing the three defect sizes -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- At fixed layer the fraction avoiding j specified points increases with
the size of the ground set. -/
theorem avoidance_ratio_mono {w v j t : ℕ} (h : w ≤ v) (hw : j+t ≤ w) :
    (w-j).choose t * v.choose t ≤ (v-j).choose t*w.choose t := by
  induction j with
  | zero => simp [Nat.mul_comm]
  | succ j ih =>
    have prev := ih (by omega)
    let a := w-j
    let b := v-j
    have hab : a ≤ b := Nat.sub_le_sub_right h _
    have ha : t < a := by dsimp [a]; omega
    have hb : t < b := by omega
    have e₁ := Nat.choose_mul_succ_eq (a-1) t
    have e₂ := Nat.choose_mul_succ_eq (b-1) t
    rw [show a-1+1=a by omega] at e₁
    rw [show b-1+1=b by omega] at e₂
    have frac : (a-t)*b ≤ (b-t)*a := by
      have h₁ := Nat.add_mul (a-t) t b
      have h₂ := Nat.add_mul (b-t) t a
      rw [Nat.sub_add_cancel ha.le] at h₁
      rw [Nat.sub_add_cancel hb.le,Nat.mul_comm b a] at h₂
      have := Nat.mul_le_mul_left t hab
      omega
    change a.choose t*v.choose t ≤ b.choose t*w.choose t at prev
    rw [show w-(j+1)=a-1 by dsimp [a]; omega, show v-(j+1)=b-1 by dsimp [b]; omega]
    apply Nat.le_of_mul_le_mul_right (c := a*b) _ (Nat.mul_pos (by omega) (by omega))
    calc
      _ = ((a-1).choose t*a)*v.choose t*b := by ac_rfl
      _ = (a.choose t*v.choose t)*((a-t)*b) := by rw [e₁]; ac_rfl
      _ ≤ (b.choose t*w.choose t)*((b-t)*a) := Nat.mul_le_mul prev frac
      _ = ((b-1).choose t*b)*w.choose t*a := by rw [e₂]; ac_rfl
      _ = _ := by ac_rfl

/-- Inclusion-exclusion for two disjoint blocks. -/
theorem box_two (v r a b : ℕ) (h : a+b ≤ v) :
    boxCount v r [a,b] + (v-a).choose r + (v-b).choose r = v.choose r+(v-a-b).choose r := by
  let V := (univ : Finset (Fin v))
  obtain ⟨A,hA,hac⟩ := exists_subset_card_eq (s := V) (n := a) (by simpa [V] using (show a ≤ v by omega))
  obtain ⟨B,hB,hbc⟩ := exists_subset_card_eq (s := V \ A) (n := b) (by simp [V,card_sdiff_of_subset hA,hac]; omega)
  have bd := hB.trans sdiff_subset
  have hd : Disjoint A B := disjoint_sdiff.mono_right hB
  have uc := card_disjoint_blocks V [A,B] r (by simpa using And.intro hA bd) (by simpa using hd)
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil,hac,hbc] at uc
  have all := covers_add_misses V r ({A,B} : Family (Fin v))
  have hm := misses_eq_biUnion V r ({A,B} : Family (Fin v))
  simp only [biUnion_insert,singleton_biUnion] at hm
  have count := card_union_add_card_inter ((V \ A).powersetCard r) ((V \ B).powersetCard r)
  have he : (V \ A).powersetCard r ∩ (V \ B).powersetCard r = (V \ (A ∪ B)).powersetCard r := by
    ext P; simp only [mem_inter,mem_powersetCard,subset_iff,mem_sdiff,mem_union]; grind
  rw [← hm,he,card_powersetCard,card_powersetCard,card_powersetCard,card_sdiff_of_subset hA,
    card_sdiff_of_subset bd,card_sdiff_of_subset (union_subset hA bd),card_union_of_disjoint hd,hac,hbc] at count
  rw [uc] at all
  have hv : V.card=v := by simp [V]
  rw [hv] at all count
  rw [Nat.sub_sub]; omega

/-- Avoiding k-29 points costs a factor of at least 64 when k(k-4)/v ≥ 6.
Sixteen equal chunks suffice for this conservative bound. -/
theorem long_avoid64 {k v : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (high : 6*v ≤ k*(k-4)) :
    64*(v-(k-29)).choose (k-2) ≤ v.choose (k-2) := by
  let q := (k-29)/16
  let a := v-(k-29)
  let r := k-2
  have hq : 60 ≤ q := by dsimp [q]; omega
  have hqk : 16*q ≤ k-29 ∧ k ≤ 16*q+44 := by dsimp [q]; omega
  have cost : v ≤ 3*q*r := by
    have p := Nat.mul_le_mul (show k ≤ 18*q by omega) (show k-4 ≤ r by dsimp [r]; omega)
    rw [show 18*q*r=6*(3*q*r) by ring] at p
    omega
  have step (i : ℕ) (hi : i ≤ 16) :
      4^i*a.choose r ≤ 3^i*(a+i*q).choose r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have bound := Nat.mul_le_mul_right q (show i ≤ 16 by omega)
      have hh := choose_factor_step (a := a+i*q) (h := q) (r := r) (p := 1) (q := 3)
        (by dsimp [r]; omega) (by dsimp [a,r]; omega) (by
          simp only [Nat.one_mul]; apply le_trans _ cost; dsimp [a,r]; omega)
      have ll := ih (by omega)
      rw [pow_succ,pow_succ,Nat.add_mul,Nat.one_mul,← Nat.add_assoc]
      calc
        _ = 4*(4^i*a.choose r) := by ac_rfl
        _ ≤ 4*(3^i*(a+i*q).choose r) := Nat.mul_le_mul_left _ ll
        _ = 3^i*(4*(a+i*q).choose r) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ hh
        _ = _ := by ac_rfl
  have h16 := step 16 le_rfl
  have hmon := Nat.choose_le_choose r (show a+16*q ≤ v by dsimp [a]; omega)
  change 64*a.choose r ≤ v.choose r
  omega

/-- In the high-density case most (k-2)-sets hit both comparison blocks. -/
theorem dense_point_loss {v k : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (high : 6*v ≤ k*(k-4)) :
    31*v.choose (k-2) ≤ 32*pointLoss v k := by
  have h := box_two v (k-2) k k (by omega)
  change pointLoss v k + _ + _ = _ at h
  have hh := long_avoid64 hk hv high
  have hm := Nat.choose_le_choose (k-2) (by omega : v-k ≤ v-(k-29))
  omega

/-- In the low-density case D₁/f(v) is smallest at the cutoff ground. -/
theorem sparse_point_loss {v k : ℕ} (hk : 1000 ≤ k) (low : k*(k-4) ≤ 6*v) :
    k^2*v.choose (k-4) ≤ 45*pointLoss v k := by
  let t := k-4
  let w := k*t/6
  have hw : w ≤ v := by dsimp [w,t]; omega
  have hw' : 6*w ≤ k*t ∧ k*t ≤ 6*w+5 := by dsimp [w]; omega
  have he : k*t+4*k=k^2 := by dsimp [t]; rw [Nat.mul_comm 4 k,← Nat.mul_add,show k-4+4=k by omega,Nat.pow_two]
  have hkk := Nat.mul_le_mul_right k hk
  have hv' : 11*k-1 ≤ w := by rw [Nat.pow_two] at he; omega
  have hnum : 2*k^2 ≤ 13*(w-k) := by rw [Nat.pow_two] at he ⊢; omega
  have wh := dense_point_loss hk hv' hw'.1
  let f (z : ℕ) := z.choose t
  have h₁ := Nat.choose_succ_right_eq w (k-3)
  have h₂ := Nat.choose_succ_right_eq w t
  rw [show k-3+1=k-2 by omega] at h₁
  rw [show t+1=k-3 by dsimp [t]; omega] at h₂
  have hc : f w*((w-k)*(w-k)) ≤ w.choose (k-2)*k^2 := by
    calc
      _ ≤ f w*((w-t)*(w-(k-3))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by dsimp [t]; omega) (by omega))
      _ = (w.choose (k-2)*(k-2))*(k-3) := by rw [h₁,show w.choose (k-3)*(w-(k-3))*(k-3)=(w.choose (k-3)*(k-3))*(w-(k-3)) by ac_rfl,h₂]; dsimp [f]; ac_rfl
      _ ≤ _ := by rw [Nat.pow_two,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))
  have hS := Nat.mul_le_mul_left (f w) (Nat.pow_le_pow_left hnum 2)
  rw [show (2*k^2)^2=4*k^2*k^2 by ring, show (13*(w-k))^2=169*((w-k)*(w-k)) by ring] at hS
  have h' : 4*k^2*f w ≤ 169*w.choose (k-2) := by
    apply Nat.le_of_mul_le_mul_right (c := k^2) _ (Nat.pow_pos (by omega))
    calc
      _ = f w*(4*k^2*k^2) := by ac_rfl
      _ ≤ _ := hS
      _ = 169*(f w*((w-k)*(w-k))) := by ac_rfl
      _ ≤ 169*(w.choose (k-2)*k^2) := Nat.mul_le_mul_left _ hc
      _ = _ := by ac_rfl
  have bound : k^2*f w ≤ 45*pointLoss w k := by rw [Nat.mul_assoc] at h'; omega
  have ratios := box_compare_terms [k,k] w v t (f v) (f w) (fun j hj => by
    rw [Nat.mul_comm (f v),Nat.mul_comm (f w)]
    exact avoidance_ratio_mono hw (by simp at hj; dsimp [t]; omega))
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,show t+2 = k-2 by dsimp [t]; omega] at ratios
  change f v*pointLoss w k ≤ f w*pointLoss v k at ratios
  have pos : 0 < f w := Nat.choose_pos (by dsimp [t]; omega)
  change k^2*f v ≤ _
  apply Nat.le_of_mul_le_mul_right (c := f w) _ pos
  calc
    _ = f v*(k^2*f w) := by ac_rfl
    _ ≤ f v*(45*pointLoss w k) := Nat.mul_le_mul_left _ bound
    _ = 45*(f v*pointLoss w k) := by ac_rfl
    _ ≤ 45*(f w*pointLoss v k) := Nat.mul_le_mul_left _ ratios
    _ = _ := by ac_rfl

end Tau4Covering
