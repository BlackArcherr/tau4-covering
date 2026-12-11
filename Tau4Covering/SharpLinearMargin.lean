module

public import Tau4Covering.ManuscriptNumbers
public import Tau4Covering.DiversitySharp
public import Tau4Covering.LinearStability
import Mathlib.Tactic.Ring

/-! # The sharper constants in Appendix Б -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- The factor 1.099 to the thirteenth power and the small degree-14
layer imply the strict 0.16 comparison in Б.2(i). -/
theorem fourteen_shadow_margin {n k : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k)
    (c : Config (Fin n) k) :
    25*((n-1).choose (k-1)+(n-k+13).choose 14)+4*(n-k).choose (k-1) <
      25*(c.family.card+(n-k+13).choose (k-1)) := by
  let r := k-1
  let a := n-k+13
  let X := (n-k).choose r
  have ratio := avoidance_decay_scaled (b := a) (r := r) (A := 1099) (B := 1000)
    (by dsimp [r]; omega) (by decide) (by dsimp [a,r]; omega) 13
  rw [show a-13=n-k by dsimp [a]; omega] at ratio
  change 1099^13*X ≤ 1000^13*a.choose r at ratio
  have small := (linear_stability_size_bounds hk lo hi).1.trans_le
    (Nat.choose_le_choose r (show n-1-k≤n-k by omega))
  change 20000*a.choose 14 < X at small
  have ref := c.lower_bound_three_blocks (by omega)
  change 6+(n-1).choose r≤c.family.card+3*X at ref
  change 25*((n-1).choose r+a.choose 14)+4*X < 25*(c.family.card+a.choose r)
  omega

private theorem power14_step {k : ℕ} (hk : 1000 ≤ k) : (k+1)^14 ≤ 2*k^14 := by
  have h := Nat.pow_le_pow_left (show 1000*(k+1) ≤ 1001*k by omega) 14
  rw [Nat.mul_pow, Nat.mul_pow] at h
  have c := Nat.mul_le_mul_right (k^14) (show (1001:ℕ)^14 ≤ 2*1000^14 by decide)
  rw [Nat.mul_assoc] at c
  omega

set_option exponentiation.threshold 1100 in
private theorem power14_small {k : ℕ} (hk : 1000 ≤ k) :
    1000000 * (12*k)^14 < 2^(k-4) := by
  induction k, hk using Nat.le_induction with
  | base => exact lt_of_lt_of_le (b := 2^240) (by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (show 240 ≤ 1000-4 by decide))
  | succ k hk ih =>
    have step := Nat.mul_le_mul_left (1000000*12^14) (power14_step hk)
    rw [Nat.mul_pow, ← Nat.mul_assoc] at ih ⊢
    rw [show k+1-4 = (k-4)+1 by omega, pow_succ]
    calc
      _ ≤ (1000000*12^14)*(2*k^14) := step
      _ = ((1000000*12^14)*k^14)*2 := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem core14_million {n k : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k) :
    1000000*(n-k+13).choose 14 < (n-1-k).choose (k-1) := by
  have hp := (Nat.choose_le_pow (n-k+13) 14).trans
    (Nat.pow_le_pow_left (show n-k+13 ≤ 12*k by omega) 14)
  have bound := (Nat.mul_le_mul_left 1000000 hp).trans_lt (power14_small hk)
  exact bound.trans_le ((Nat.pow_le_pow_right (n := 2) (by decide) (show k-4≤k-1-1 by omega)).trans
    (choose_lower_shift (by omega) (by omega)))

private theorem private_ratio_tight {r b : ℕ} (hr : 999 ≤ r) (hmax : b ≤ 11*r+10) :
    30231*b*(b-1) + 30000*r*(b-1) ≤ 4000000*r*(r-1) := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 30231 hmax) (show b-1 ≤ 11*r+10 by omega)
  have h2 := Nat.mul_le_mul_left (30000*r) (show b-1 ≤ 11*r+10 by omega)
  apply (Nat.add_le_add h1 h2).trans
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 999+s-1 = 998+s by omega]
  ring_nf
  omega

/-- A core with at least 400 edges exceeds the FOT loss by at least the margin
needed in B.2. Both sides are integer counts on the appropriate punctured ground. -/
theorem large_critical_loss_tight {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n))
    (hM : Critical M 3) (hs : (M : Set (Finset (Fin n))).Sized k)
    (hout : ∀ A ∈ M, x ∉ A) (hcount : 400 ≤ M.card) :
    10000*(misses (univ.erase c.center) (k-1) c.core).card + 231*(n-1-k).choose (k-1) ≤
      10000*(misses (univ.erase x) (k-1) M).card := by
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  have hv : V.card = n-1 := by simp [V, card_erase_of_mem]
  have hV : ∀ A ∈ M, A ⊆ V := fun A h => subset_erase.mpr ⟨subset_univ _, hout A h⟩
  have h₀ := c.misses_upper (by omega)
  have hpriv := hM.count_private (r := k-1) hV (fun _ h => hs h) (by omega) (by omega)
  rw [hv] at hpriv
  have h400 := (Nat.mul_le_mul_right ((b-2).choose (r-2)) hcount).trans hpriv
  have hr : 999 ≤ r := by dsimp [r]; omega
  have hb : r ≤ b := by dsimp [r,b]; omega
  have hm : b ≤ 11*r+10 := by dsimp [r,b]; omega
  have rat := private_ratio_tight hr hm
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let H := (b-2).choose (r-2)
  have hW : b*W = U*r := by
    have hh := Nat.add_one_mul_choose_eq (b-1) (r-1)
    rwa [show b-1+1 = b by omega, show r-1+1 = r by omega] at hh
  have hH : (b-1)*H = W*(r-1) := by
    have hh := Nat.add_one_mul_choose_eq (b-2) (r-2)
    rwa [show b-2+1 = b-1 by omega, show r-2+1 = r-1 by omega] at hh
  have hN : 30231*U + 30000*W ≤ 4000000*H := by
    apply Nat.le_of_mul_le_mul_right (c := b*(b-1)) _ (by have := Nat.mul_pos (show 0 < b by omega) (show 0 < b-1 by omega); omega)
    calc
      _ = 30231*b*(b-1)*U + 30000*(b-1)*(b*W) := by rw [Nat.add_mul]; ac_rfl
      _ = (30231*b*(b-1)+30000*r*(b-1))*U := by rw [hW, Nat.add_mul]; ac_rfl
      _ ≤ (4000000*r*(r-1))*U := Nat.mul_le_mul_right _ rat
      _ = 4000000*(b*((b-1)*H)) := by rw [hH]; rw [show b*(W*(r-1)) = (b*W)*(r-1) by ac_rfl, hW]; ac_rfl
      _ = _ := by ac_rfl
  change _ ≤ 3*(U + W) at h₀
  change 400*H ≤ (misses V r M).card at h400
  change 10000*_ + 231*U ≤ 10000*(misses V r M).card
  omega

private theorem sharp_few_clusters {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (ht : CoverAtLeast M 3)
    (hs : (M : Set (Finset (Fin n))).Sized k) (hout : ∀ A ∈ M, x ∉ A)
    (hm : M.card < 400)
    (small : 100000*(misses (univ.erase x) (k-1) M).card <
      100000*(misses (univ.erase c.center) (k-1) c.core).card + 74*(n-1-k).choose (k-1)) :
    ∃ C : Finset (Family (Fin n)), C.biUnion id = M ∧ (C : Set (Family (Fin n))).PairwiseDisjoint id ∧
      (C.card = 3 ∨ C.card = 4) ∧ (∀ S ∈ C, Linked 250 S ∧ (heart (univ.erase x) S).Nonempty) ∧
      (∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ A ∈ S, ∀ B ∈ T, 250 < (A \ B).card) ∧
      1000000*(∑ S ∈ C, (misses (univ.erase x) (k-1) S).card) <
        1000000*(3*(n-1-k).choose (k-1)+3*(n-1-k-1).choose (k-2)) + 744*(n-1-k).choose (k-1) := by
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let loss (S : Family (Fin n)) := (misses V r S).card
  let L₀ := (misses (univ.erase c.center) r c.core).card
  have hv : V.card = n-1 := by simp [V,card_erase_of_mem]
  have sub {A} (hA : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,hout _ hA⟩
  have pos : 0 < U := Nat.choose_pos (by dsimp [r,b]; omega)
  have theta := (linear_cluster_numbers hk hn hmax).2.2.1
  change 1000*(2*(b-1).choose (r-1)) ≤ 1001*U at theta
  have h₀ := c.misses_upper (by omega)
  change L₀ ≤ 3*(U + (b-1).choose (r-1)) at h₀
  change 100000*loss M < 100000*L₀ + 74*U at small
  have upper : 100000*loss M < 454000*U := by omega
  obtain ⟨C,hC,hd,hL,hsep⟩ := exists_clusters M 250 hs
  have rel {S} (h : S ∈ C) : S ⊆ M := fun A ha => hC ▸ mem_biUnion.mpr ⟨S,h,ha⟩
  have hsum := cluster_loss_pairs (V := V) (r := r) C ((b-251).choose r) hd (by
    intro S hS T hT hn A hA B hB
    rw [avoiding_pair_card _ (sub (rel hS hA)) (sub (rel hT hB)), hs (rel hS hA), hv]
    exact Nat.choose_le_choose _ (by have := hsep T hT S hS hn.symm B hB A hA; dsimp [b]; omega))
  rw [hC] at hsum
  change ∑ S ∈ C, loss S ≤ loss M + M.card.choose 2*(b-251).choose r at hsum
  have hε := cluster_cross_error (m := M.card) hk hn hmax (by omega)
  change 250000*(M.card.choose 2*(b-251).choose r)<U at hε
  have baseline (S) (hS : S ∈ C) : U ≤ loss S := by
    obtain ⟨E,he⟩ := (hL _ hS).nonempty
    have incl : (V \ E).powersetCard r ⊆ misses V r S := by
      rw [misses_eq_biUnion]
      exact subset_biUnion_of_mem (fun A => (V \ A).powersetCard r) he
    simpa [U,b,loss,card_sdiff_of_subset (sub (rel hS he)),hv,hs (rel hS he)] using card_le_card incl
  have htot := Finset.sum_le_sum baseline
  rw [sum_const_nat (fun _ _ => rfl)] at htot
  have high : C.card ≤ 4 := by
    by_contra! h
    have hh := Nat.mul_le_mul_right U (show 5 ≤ C.card by omega)
    omega
  have hnear := avoidance_decay (b := b) (r := r) (by dsimp [r]; omega)
    (by dsimp [r,b]; omega) 250
  have hclose : 10*(b-250).choose r ≤ U := by
    apply Nat.le_of_mul_le_mul_left (c := 91^250) _ (by decide)
    calc
      _ = (10*91^250)*(b-250).choose r := by ac_rfl
      _ ≤ 100^250*(b-250).choose r := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := hnear
  have hearts (S) (hS : S ∈ C) : (heart V S).Nonempty := by
    by_contra! he
    have hh := (hL _ hS).heart_loss (r := r) (by dsimp [r]; omega)
      (fun A ha => sub (rel hS ha)) (fun A ha => hs (rel hS ha))
    rw [he,card_empty,Nat.sub_zero,hv] at hh
    change 250*U + k*(U-(b-250).choose r) ≤ 250*loss S at hh
    have hk' := Nat.mul_le_mul_right (U-(b-250).choose r) hk
    have mon : loss S ≤ loss M := card_le_card (misses_mono (rel hS))
    omega
  have lower := cluster_count_of_hearts V C (hC.symm ▸ ht) hearts
  have budget : 1000000*(∑ S ∈ C, loss S) < 1000000*(3*U+3*(b-1).choose (r-1))+744*U := by omega
  exact ⟨C,hC,hd,by omega,fun S h => ⟨hL S h,hearts S h⟩,hsep,budget⟩

private theorem sharp_critical_gap {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (hm : M.card < 400)
    (hc : Critical M 3) (hs : (M : Set (Finset (Fin n))).Sized k)
    (hi : (M : Set (Finset (Fin n))).Intersecting) (hout : ∀ A ∈ M, x ∉ A)
    (hnc : ¬ ∃ d : Config (Fin n) k, d.center=x ∧ d.core=M) :
    100000*(misses (univ.erase c.center) (k-1) c.core).card + 74*(n-1-k).choose (k-1) ≤
      100000*(misses (univ.erase x) (k-1) M).card := by
  by_contra! hsmall
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let E₂ := (b-2).choose (r-2)
  let E₃ := (b-3).choose (r-3)
  let L (S : Family (Fin n)) := (misses V r S).card
  let Star (S : Family (Fin n)) := S.card=3 ∧ k ≤ (heart V S).card+1
  obtain ⟨hU,_,hW,h₂,h₃,_⟩ := linear_cluster_numbers hk hn hmax
  change 0 < U at hU
  change 1000*(2*W) ≤ 1001*U at hW
  change U ≤ 144*E₂ at h₂
  change U ≤ 1728*E₃ at h₃
  have sharp := iota_linear hk hn hmax
  change 744*U < 1000000*E₃ at sharp
  obtain ⟨C,hC,hdis,hcases,hheart,_hsep,hbudget⟩ := sharp_few_clusters hk hn hmax c x M hc.1 hs hout hm hsmall
  change 1000000*(∑ S ∈ C, L S) < 1000000*(3*U+3*W)+744*U at hbudget
  have P (S : Family (Fin n)) (hh : S ∈ C) : ClusterPrices S M.card (L S) U W E₂ E₃ (Star S) :=
    cluster_prices hk hn hmax x M S hi hc hs hout (fun _ ha => hC ▸ mem_biUnion.mpr ⟨S,hh,ha⟩)
      (hheart S hh).1.nonempty
  have nonempty (S) (hh : S ∈ C) : 0 < S.card := card_pos.mpr (hheart S hh).1.nonempty
  have cards := card_biUnion hdis
  rw [hC] at cards
  rcases hcases with h3 | h4
  · obtain ⟨S,T,R,hEq,hST,hSR,hTR,sortS,sortT⟩ := sorted_clusters_three C h3
    subst C
    have ns : S ∉ ({T,R} : Finset _) := by simp [hST,hSR]
    have nt : T ∉ ({R} : Finset _) := by simp [hTR]
    simp only [sum_insert ns,sum_insert nt,sum_singleton,id_eq] at cards hbudget
    have he : S ∪ T ∪ R = M := by simpa [union_assoc] using hC
    have hI : ((S ∪ T ∪ R : Family (Fin n)) : Set (Finset (Fin n))).Intersecting := by rwa [he]
    have hCrit : Critical (S ∪ T ∪ R) 3 := by rwa [he]
    have hsz (A) (hA : A ∈ S ∪ T ∪ R) : A.card=k := hs (he ▸ hA)
    have ho (A) (hA : A ∈ S ∪ T ∪ R) : x ∉ A := hout A (he ▸ hA)
    have hV (A) (hA : A ∈ S ∪ T ∪ R) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,ho A hA⟩
    have hearts (J) (hj : J ∈ ({S,T,R} : Finset _)) := (hheart J hj).2
    have sing := not_two_singletons hI hCrit.1 (hearts R (by simp)) hV
    have stars := not_single_two_stars (by omega : 2 ≤ k) S T R hI hCrit.1 hsz hV hearts
    obtain ⟨s,t,r⟩ := prices_three_of_slacks S T R M.card U W E₂ E₃ (L S) (L T) (L R)
      (Star S) (Star T) (Star R) (P S (by simp)) (P T (by simp)) (P R (by simp))
      (nonempty S (by simp)) sortS sortT (by simpa [Nat.add_assoc] using cards)
      sing stars (by simp only [Nat.add_assoc] at *; omega) (by simp only [Nat.add_assoc] at *; omega)
    obtain ⟨d,hx,hd⟩ := unit_pairs_core x S T R hI hCrit hsz ho hearts s t r
    exact hnc ⟨d,hx,hd.trans he⟩
  · obtain ⟨A,B,S,T,hEq,ha,hb,hst,o₁,o₂,o₃⟩ := sorted_clusters_four C h4
    subst C
    have hnS : S ∉ ({T} : Finset _) := by simp [hst]
    simp only [sum_insert ha,sum_insert hb,sum_insert hnS,sum_singleton,id_eq] at cards hbudget
    exact prices_four_of_slacks A B S T M.card U W E₂ E₃ (L A) (L B) (L S) (L T)
      (Star A) (Star B) (Star S) (Star T) (P A (by simp)) (P B (by simp)) (P S (by simp))
      (P T (by simp)) (by simpa [Nat.add_assoc] using cards)
      (at_least_five hi hc.1) o₁ o₂ o₃ (by simp only [Nat.add_assoc] at *; omega) (by simp only [Nat.add_assoc] at *; omega) (by simp only [Nat.add_assoc] at *; omega)

/-- The 0.00074 critical-core gap used in the remark after Б.12. -/
theorem critical_gap_740 {n k : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (hc : Critical M 3)
    (sz : (M : Set (Finset (Fin n))).Sized k) (inter : (M : Set (Finset (Fin n))).Intersecting)
    (out : ∀ A ∈ M, x ∉ A) (none : ¬∃ d : Config (Fin n) k, d.center=x ∧ d.core=M) :
    100000*(misses (univ.erase c.center) (k-1) c.core).card+74*(n-1-k).choose (k-1) ≤
    100000*(misses (univ.erase x) (k-1) M).card := by
  by_cases small : M.card<400
  · exact sharp_critical_gap hk lo hi c x M small hc sz inter out none
  · have := large_critical_loss_tight hk lo hi c x M hc sz out (by omega)
    omega

theorem linear_stability_700 {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (hnc : ¬ ContainedInCopy F c.family) :
    10000*F.card + 7*(n-1-k).choose (k-1) ≤ 10000*c.family.card := by
  by_contra! hnear
  have sm : ∃ x, (away F x).card < (n-k+13).choose 14 := by
    by_contra! h
    have d := diversity_aprime (s := 14) (by omega) hn (by omega) F hs hi (by
      rwa [show n-k+14-1=n-k+13 by omega])
    rw [show n-k+14-1=n-k+13 by omega] at d
    have s := fourteen_shadow_margin hk hn hmax c
    have := Nat.choose_le_choose (k-1) (show n-1-k≤n-k by omega)
    omega
  obtain ⟨x,hsmall⟩ := sm
  let G := away F x
  let V := (univ : Finset (Fin n)).erase x
  have hr : k-1+1=k := by omega
  have sized : (F : Set (Finset (Fin n))).Sized (k-1+1) := by rwa [hr]
  have contained := subset_star_away (x := x) (V := univ) (fun _ _ => subset_univ _) sized hi
  change F ⊆ star univ x (k-1) G at contained
  have hsG : (G : Set (Finset (Fin n))).Sized k := fun _ h => hs (mem_away.mp h).1
  have hout : ∀ A ∈ G, x ∉ A := fun _ h => (mem_away.mp h).2
  obtain ⟨M,hM,hcrit⟩ := exists_critical_subset (coverAtLeast_away (x := x) ht)
  have sizeM : (M : Set (Finset (Fin n))).Sized k := fun _ h => hsG (hM h)
  have intM : (M : Set (Finset (Fin n))).Intersecting :=
    fun _ h _ h' => hi (mem_away.mp (hM h)).1 (mem_away.mp (hM h')).1
  have outM : ∀ A ∈ M, x ∉ A := fun _ h => hout _ (hM h)
  have hU := core14_million hk hn hmax
  change G.card < _ at hsmall
  have hu := card_le_card contained
  rw [card_star _ _ _ _ hout] at hu
  change F.card ≤ G.card+(coversOf V (k-1) G).card at hu
  have hcnt (d : Config (Fin n) k) : d.family.card =
      6 + (coversOf (univ.erase d.center) (k-1) d.core).card := by
    rw [Config.family,card_star _ _ _ _ (fun _ => d.outside_core),d.card_core]
  obtain ⟨d,hx,he⟩ : ∃ d : Config (Fin n) k, d.center=x ∧ d.core=M := by
    by_contra hnone
    have gap := critical_gap_740 hk hn hmax c x M hcrit sizeM intM outM hnone
    change 100000*(misses (univ.erase c.center) (k-1) c.core).card + 74*(n-1-k).choose (k-1) ≤
      100000*(misses V (k-1) M).card at gap
    have h₁ := covers_add_misses V (k-1) M
    have h₂ := covers_add_misses (univ.erase c.center) (k-1) c.core
    have hv : V.card=n-1 := by simp [V,card_erase_of_mem]
    rw [hv] at h₁
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h₂
    have hmono := card_le_card (coversOf_antitone (V := V) (r := k-1) hM)
    change (coversOf V (k-1) G).card ≤ _ at hmono
    rw [hcnt c] at hnear
    omega
  obtain ⟨σ,_,_,hσ⟩ := c.exists_relabel d
  apply hnc
  refine ⟨σ,?_⟩
  rw [hσ]
  have hcore : d.core ⊆ G := he ▸ hM
  suffices G = d.core by simpa only [Config.family,hx,← this] using contained
  by_contra hnG
  have loss := d.extra_edge_loss (by omega) G (ssubset_of_subset_of_ne hcore (Ne.symm hnG)) hsG
    (by simpa only [hx] using hout)
  rw [hx] at loss
  change (coversOf V (k-1) G).card + (n-1-k-3).choose (k-4) ≤ (coversOf V (k-1) d.core).card at loss
  have h₃ := iota_linear hk hn hmax
  have same := (d.isCopy c).card_eq
  rw [hcnt d,hx] at same
  change 6+(coversOf V (k-1) d.core).card = c.family.card at same
  omega

end Tau4Covering
