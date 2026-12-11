module

public import Tau4Covering.BinaryCore
import Mathlib.Tactic.Ring

/-! # The cardinal bounds for higher covering numbers on 2k+1 points -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- Proposition Г.2, including attainment of the stated lower bound by a
completed star on 2k+1 points. -/
theorem projective_family {n k t : ℕ} (ht : 3 ≤ t) (hk : 2^t ≤ k)
    (div : 2^(t-1) ∣ k) (hn : n=2*k+1) :
    ∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧
      CoverAtLeast F (t+1) ∧ F.card+(2^t-1)*(k-1)=(2*k).choose (k-1) := by
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  have v : V.card=2*k := by simp [V,card_erase_of_mem,hn]
  obtain ⟨G,szG,sub,sz,hi,cov,_,_,dist⟩ := projective_core V ht hk div v.ge
  have pos := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  change 8 ≤ 2^t at pos
  have tk : t<k := (Nat.lt_two_pow_self (n := t)).trans_le hk
  let r := k-1
  let F := star univ x r G
  have unif : (G : Set (Finset (Fin n))).Sized (r+1) := by rwa [show r+1=k by dsimp [r]; omega]
  have noMeet : (G : Set (Finset (Fin n))).PairwiseDisjoint (fun A => (V \ A).powersetCard r) := by
    intro A ha B hb ne
    change Disjoint ((V \ A).powersetCard r) ((V \ B).powersetCard r)
    rw [Finset.disjoint_iff_inter_eq_empty,← card_eq_zero,avoiding_pair_card _ (sub A ha) (sub B hb),v,sz ha]
    have d := dist _ ha _ hb ne
    change 2*(B \ A).card=k at d
    exact Nat.choose_eq_zero_of_lt (by dsimp [r]; omega)
  have miss : (misses V r G).card=G.card*k := by
    rw [misses_eq_biUnion,card_biUnion noMeet]
    apply sum_const_nat
    intro A h
    rw [card_powersetCard,card_sdiff_of_subset (sub A h),v,sz h,show 2*k-k=k by omega]
    dsimp [r]
    rw [Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
  have all := covers_add_misses V r G
  rw [v,miss] at all
  have card := card_star univ x r G (fun A h => (subset_erase.mp (sub A h)).2)
  change F.card=G.card+(coversOf V r G).card at card
  have comp : (2^t-1)*(k-1)+(2^t-1)=(2^t-1)*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  refine ⟨F,?_,intersecting_star hi,?_,?_⟩
  · have h := sized_star (x := x) (V := univ) unif
    change (F : Set (Finset (Fin n))).Sized (r+1) at h
    rwa [show r+1=k by dsimp [r]; omega] at h
  · apply coverAtLeast_star sub (fun A h => (sz h) ▸ tk) (by dsimp [r]; omega) _ cov
    simp only [card_univ,Fintype.card_fin]; dsimp [r]; omega
  · rw [szG] at card all; change _=(2*k).choose r; omega

/-- Proposition Г.1 applied to every punctured core of a τ≥5 family. -/
theorem thirteen_outside {n k : ℕ} (hn : n=2*k+1)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 5) (x : Fin n) :
    13 ≤ (away F x).card := by
  exact exponential_core_lower (univ.erase x) (t := 4) (by decide) (by simp [card_erase_of_mem,hn])
    _ (fun A h => subset_erase.mpr ⟨subset_univ A,(mem_away.mp h).2⟩)
    (fun _ h => sz (mem_away.mp h).1) (fun _ h _ h' => hi (mem_away.mp h).1 (mem_away.mp h').1) (coverAtLeast_away cov)

private theorem tau_five_large {n k : ℕ} (hk : 15 ≤ k) (hn : n=2*k+1)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (x : Fin n)
    (minimum : ∀ y, (away F x).card ≤ (away F y).card) (large : k+1 ≤ (away F x).card) :
    2*F.card+(k+1)*(k-2) ≤ 2*(2*k).choose (k-1) ∨ F.card+20*k<(2*k).choose (k-1) := by
  have hh := window_large_core (s := 0) (by omega) (by omega) F sz hi x minimum (by simpa using large)
  rw [show n-1=2*k by omega] at hh
  have u : k.choose (k-1)=k := by rw [Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
  simp only [Nat.add_zero,u] at hh
  rcases hh with h|h
  · left
    have eq := Nat.choose_mul_succ_eq k (k-1)
    rw [u,show k+1-(k-1)=2 by omega] at eq
    have lin : (k+1)*(k-2)+2*(k+1)=k*(k+1) := by
      rw [Nat.mul_comm (k+1),← Nat.add_mul,show k-2+2=k by omega]
    omega
  · exact Or.inr h

private theorem tau_five_medium {n k : ℕ} (hk : 15 ≤ k) (hn : n=2*k+1)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (x : Fin n) :
    let m := (away F x).card
    2*F.card+2*m*(k-1) ≤ 2*(2*k).choose (k-1)+m*(m-1) := by
  let V := (univ : Finset (Fin n)).erase x
  let M := away F x
  have hv : V.card=2*k+0 := by simp [V,card_erase_of_mem,hn]
  have misses := window_miss_bound V M (by omega) hv
    (fun A h => subset_erase.mpr ⟨subset_univ A,(mem_away.mp h).2⟩) (fun _ h => sz (mem_away.mp h).1)
  have cap := close_pairs_total M 1
  have u : k.choose (k-1)=k := by rw [Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
  simp only [Nat.add_zero,Nat.zero_add,u,Nat.choose_self,Nat.mul_one] at misses
  have upper := card_le_card (subset_star_away (x := x) (V := univ) (r := k-1) (fun _ _ => subset_univ _)
    (by rwa [show k-1+1=k by omega]) hi)
  rw [card_star _ _ _ _ (fun A h => (mem_away.mp h).2)] at upper
  change F.card ≤ M.card+(coversOf V (k-1) M).card at upper
  have total := covers_add_misses V (k-1) M
  rw [hv,Nat.add_zero] at total
  have eq := Nat.mul_add (2*M.card) (k-1) 1
  rw [show k-1+1=k by omega,Nat.mul_one] at eq
  change 2*F.card+2*M.card*(k-1) ≤ 2*(2*k).choose (k-1)+M.card*(M.card-1)
  omega

/-- Corollary Г.3(b), including the additive correction of 78. -/
theorem tau_five_upper {n k : ℕ} (hk : 15 ≤ k) (hn : n=2*k+1) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (ht : CoverAtLeast F 5) : F.card+13*(k-1) ≤ (2*k).choose (k-1)+78 := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨x,_,min⟩ := exists_min_image (univ : Finset (Fin n)) (fun y => (away F y).card) ⟨z,mem_univ _⟩
  let m := (away F x).card
  have low : 13 ≤ m := thirteen_outside hn F sz hi ht x
  by_cases large : k+1 ≤ m
  · rcases tau_five_large hk hn F sz hi x (fun y => min y (mem_univ _)) large with h|h
    · have num : 26*(k-1) ≤ (k+1)*(k-2)+156 := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [show 15+j-1=14+j by omega,show 15+j-2=13+j by omega]; ring_nf; omega
      omega
    · omega
  · have h := tau_five_medium hk hn F sz hi x
    change 2*F.card+2*m*(k-1) ≤ _ + m*(m-1) at h
    have num : 26*(k-1)+m*(m-1) ≤ 2*m*(k-1)+156 := by
      obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le low
      obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ k)
      have square : i ≤ i^2 := by simpa [Nat.pow_two] using Nat.le_mul_self i
      rw [ej,ei,show 13+i+j-1=12+i+j by omega,show 13+i-1=12+i by omega]; ring_nf; omega
    omega

/-- Corollary Г.3(a). -/
theorem tau_five_lower {n k : ℕ} (hk : 16 ≤ k) (div : 8 ∣ k) (hn : n=2*k+1) :
    ∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧
      CoverAtLeast F 5 ∧ F.card+15*(k-1)=(2*k).choose (k-1) :=
  projective_family (t := 4) (by decide) hk div hn

/-- Corollary Г.3(c). Every maximum-degree point in every maximizing
family leaves between thirteen and fifteen edges outside it. -/
theorem tau_five_maximizer_core {n k : ℕ} (hk : 128 ≤ k) (div : 8 ∣ k) (hn : n=2*k+1)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 5)
    (maximal : ∀ G : Family (Fin n), (G : Set (Finset (Fin n))).Sized k →
      (G : Set (Finset (Fin n))).Intersecting → CoverAtLeast G 5 → G.card ≤ F.card)
    (x : Fin n) (minimum : ∀ y, (away F x).card ≤ (away F y).card) :
    13 ≤ (away F x).card ∧ (away F x).card ≤ 15 := by
  refine ⟨thirteen_outside hn F sz hi ht x,?_⟩
  obtain ⟨G,gsize,gi,gcov,gcard⟩ := tau_five_lower (by omega) div hn
  have great := maximal G gsize gi gcov
  let m := (away F x).card
  change m ≤ 15
  by_contra! h
  by_cases large : k+1 ≤ m
  · rcases tau_five_large (by omega) hn F sz hi x minimum large with b|b
    · have num : 30*(k-1) < (k+1)*(k-2) := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
        rw [show 128+j-1=127+j by omega,show 128+j-2=126+j by omega]; ring_nf; omega
      omega
    · omega
  · have b := tau_five_medium (by omega) hn F sz hi x
    change 2*F.card+2*m*(k-1) ≤ _ + m*(m-1) at b
    have num : 30*(k-1)+m*(m-1) < 2*m*(k-1) := by
      have l : 16 ≤ m := by omega
      obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le l
      obtain ⟨j,ej⟩ := Nat.exists_eq_add_of_le (by omega : m≤k)
      have bound : 112 ≤ i+j := by omega
      have square : i ≤ i^2 := by simpa [Nat.pow_two] using Nat.le_mul_self i
      rw [ej,ei,show 16+i+j-1=15+i+j by omega,show 16+i-1=15+i by omega]; ring_nf; omega
    omega

end Tau4Covering
