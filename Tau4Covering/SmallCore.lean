module

public import Tau4Covering.MediumCore
public import Tau4Covering.PeelingEstimates
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # The small core in the large-ground proof (Lemma 8.1 for extremality) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private theorem diagonal_choose (a k : ℕ) (j : ℕ) :
    a.choose k ≤ (a+j).choose (k+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a+(j+1)=a+j+1 by omega,show k+(j+1)=k+j+1 by omega,Nat.choose_succ_succ']; omega

theorem no_singleton_layers {n k : ℕ} (hk : 7 ≤ k)
    (F R : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (hR : (R : Set (Finset (Fin n))).Intersecting) (rank : ∀ A ∈ R, A.card < 7)
    (counts : ∀ j, (R.filter (fun A => A.card=j)).card ≤ 7^j)
    (nos : ∀ x, {x} ∉ R) (tail : (uncovered F R).card ≤ peelingTail n k 7) :
    F.card ≤ peelingTail n k 7+(7^2*k^2+7^3*k+7^4+7^5+7^6)*(n-4).choose (k-4) := by
  let V := (univ : Finset (Fin n))
  let B := (n-4).choose (k-4)
  have Fs : F ⊆ V.powersetCard k := fun A ha => mem_powersetCard.mpr ⟨subset_univ _,hs ha⟩
  let L (j : ℕ) := R.filter (fun A => A.card=j)
  let g (j : ℕ) := if j=2 then k^2 else if j=3 then k else 1
  have branch (A) (ha : A ∈ R) (j : ℕ) (hc : A.card=j) (hj : 2 ≤ j) :
      (extensions F A).card ≤ g j*B := by
    by_cases h : j=2 ∨ j=3
    · have hsmall : A.card ≤ 4 := by omega
      have hh := uniform_extensions_bound V F hs (fun _ _ => subset_univ _) hi ht (by omega) le_rfl A hsmall
      rcases h with rfl | rfl <;> simpa [V,g,B,hc] using hh
    · obtain ⟨D,hd,h₄⟩ := exists_subset_card_eq (s := A) (n := 4) (by omega)
      have hsub : extensions F A ⊆ extensions F D := fun P hp =>
        mem_extensions.mpr ⟨(mem_extensions.mp hp).1, hd.trans (mem_extensions.mp hp).2⟩
      have hD := extensions_binom Fs (subset_univ D) (by omega : D.card ≤ k)
      have h₂ : j ≠ 2 := fun hh => h (.inl hh)
      have h₃ : j ≠ 3 := fun hh => h (.inr hh)
      simpa [V,g,B,h₄,h₂,h₃] using (card_le_card hsub).trans hD
  have layer (i : ℕ) : ((L (i+2)).biUnion (extensions F)).card ≤ (7^(i+2)*g (i+2))*B := by
    have hh := card_biUnion_le.trans ((sum_le_sum (fun A (ha : A ∈ L (i+2)) =>
      branch A (mem_filter.mp ha).1 _ (mem_filter.mp ha).2 (by omega))).trans_eq (sum_const_nat (fun _ _ => rfl)))
    exact hh.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (counts _))
  have sub : F ⊆ uncovered F R ∪ (range 5).biUnion (fun i => (L (i+2)).biUnion (extensions F)) := by
    intro P hP
    by_cases h : ∃ A ∈ R, A ⊆ P
    · obtain ⟨A,ha,hA⟩ := h
      have h0 := hR.ne_bot ha
      have hnone : A.card ≠ 0 := fun e => h0 (card_eq_zero.mp e)
      have hno1 : A.card ≠ 1 := fun e => by
        obtain ⟨x,hx⟩ := card_eq_one.mp e; exact nos x (hx ▸ ha)
      have hh := rank A ha
      refine mem_union_right _ (mem_biUnion.mpr ⟨A.card-2,mem_range.mpr (by omega),?_⟩)
      exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,by omega⟩,mem_extensions.mpr ⟨hP,hA⟩⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hP,h⟩)
  have all := (card_le_card sub).trans (card_union_le ..)
  have sumL := card_biUnion_le.trans (sum_le_sum (s := range 5) (fun i _ => layer i))
  simp [sum_range_succ,g] at sumL
  have coeff := Nat.add_mul (7^2*k^2+7^3*k+7^4+7^5) (7^6) B
  change F.card ≤ peelingTail n k 7+(7^2*k^2+7^3*k+7^4+7^5+7^6)*B
  simp only [Nat.add_mul,Nat.reducePow] at *; omega

private theorem no_singleton_bound {n k : ℕ} (hk : 1000 ≤ k) (hn : 2*k^2 ≤ n)
    (F R : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (hR : (R : Set (Finset (Fin n))).Intersecting) (rank : ∀ A ∈ R, A.card < 7)
    (counts : ∀ j, (R.filter (fun A => A.card=j)).card ≤ 7^j)
    (nos : ∀ x, {x} ∉ R) (tail : (uncovered F R).card ≤ peelingTail n k 7) :
    F.card ≤ 60*k^2*(n-4).choose (k-4) := by
  let B := (n-4).choose (k-4)
  have raw := no_singleton_layers (by omega) F R hs hi ht hR rank counts nos tail
  have t := peeling_tail_bound (by omega : 100 ≤ k) hn (by omega : 7 ≤ k)
  have htB := diagonal_choose (n-7) (k-7) 3
  rw [show n-7+3=n-4 by have := Nat.mul_le_mul_right k hk; rw [Nat.pow_two] at hn; omega,
    show k-7+3=k-4 by omega] at htB
  have tailB := t.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left (7^7) htB))
  have kk := Nat.mul_le_mul_right k hk
  have coef : 4*7^7 + 7^2*k^2 + 7^3*k + 7^4+7^5+7^6 ≤ 60*k^2 := by rw [Nat.pow_two k]; omega
  have final := Nat.mul_le_mul_right B coef
  change _ ≤ 4*(7^7*B) at tailB
  change F.card ≤ peelingTail n k 7+_*B at raw
  change F.card ≤ 60*k^2*B
  simp only [Nat.add_mul,Nat.reducePow,Nat.reduceMul] at raw tailB final; omega

private theorem quadratic_core_cases {n k : ℕ} (hk : 1000 ≤ k) (hn : 2*k^2 ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) :
    (∃ x, (away F x).card ≤ peelingTail n k 7) ∨
    (F.card+k*(n-4).choose (k-4) < c.family.card ∧
      2*F.card+referenceTail (n-1-k) k < 2*c.family.card) := by
  obtain ⟨R,hI,hr,hcount,hsingle,hcost⟩ := peel_to_rank (univ : Finset (Fin n)) F (by decide : 1 ≤ 7)
    (by omega) hi (fun A ha => mem_powersetCard.mpr ⟨subset_univ _,hs ha⟩)
  simp only [card_univ,Fintype.card_fin] at hcost
  by_cases hx : ∃ x, {x} ∈ R
  · obtain ⟨x,hx⟩ := hx
    have eq : uncovered F R = away F x := by rw [hsingle x hx]; ext; simp [uncovered]
    rw [eq] at hcost
    exact Or.inl ⟨x,hcost⟩
  · push Not at hx
    have upper := no_singleton_bound hk hn F R hs hi ht hI (fun _ ha => (hr _ ha).2) hcount hx hcost
    have hkk := Nat.mul_le_mul_right k hk
    have hnk : 1000*k ≤ n := by rw [Nat.pow_two] at hn; omega
    have hl := c.subblocks_lower (m := k-1) (by omega) le_rfl
    have cost : 2*(k-2)*(k-4) ≤ n-4-2*(k-2) := by
      have h' := Nat.mul_le_mul_left (k-2) (Nat.sub_le k 4)
      have e : (k-2)*k + 2*k = k^2 := by rw [← Nat.add_mul,show k-2+2=k by omega,Nat.pow_two]
      rw [Nat.mul_assoc]; omega
    have keep := choose_keep_blocks (a := n-4) (h := k-2) (r := k-4) 3 (by omega) (by omega) cost
    have hidx : n-4-3*(k-2)=n-1-3*(k-1) := by omega
    rw [hidx] at keep
    let B := (n-1-3*(k-1)).choose (k-4)
    have hpos : 0 < B := Nat.choose_pos (by omega)
    have coef : 488*k^2 < (k-1)^3 := by
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 1000+a-1=999+a by omega]
      ring_nf; omega
    have cmp := Nat.mul_lt_mul_of_pos_right coef hpos
    have u := upper.trans (Nat.mul_le_mul_left (60*k^2) keep)
    change F.card ≤ 60*k^2*(8*B) at u
    rw [show 60*k^2*(8*B)=480*k^2*B by ring] at u
    change (k-1)^3*B ≤ _ at hl
    let v := n-1-k
    have drop := choose_drop (v-1) (k-1) (k-3) (by dsimp [v]; omega) (by omega)
    rw [show v-1-(k-1)=v-k by dsimp [v]; omega,show k-3-1=k-4 by omega] at drop
    have costT : referenceTail v k ≤ k*(n-4).choose (k-4) := by
      have m := Nat.mul_le_mul (Nat.sub_le k 1) (Nat.choose_le_choose (k-4) (by dsimp [v]; omega : v-1-1 ≤ n-4))
      unfold referenceTail; omega
    have extra := costT.trans (Nat.mul_le_mul_left k keep)
    change referenceTail v k ≤ k*(8*B) at extra
    have large : 8*k ≤ 8*k^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    have l := Nat.mul_le_mul_right B large
    rw [show k*(8*B)=8*k*B by ring] at extra
    have layer := Nat.mul_le_mul_left k keep
    change k*(n-4).choose (k-4) ≤ k*(8*B) at layer
    rw [show k*(8*B)=8*k*B by ring] at layer
    rw [show 488*k^2*B=480*k^2*B+8*k^2*B by ring] at cmp
    exact Or.inr ⟨by omega,by change 2*F.card+referenceTail v k < _; omega⟩

/-- Every competitive family in the long range has a core of at most
one tenth of the reference (k-4)-layer. -/
theorem near_small_core {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) (hb : 2*c.family.card ≤ 2*F.card+referenceTail (n-1-k) k) :
    ∃ x, 10*(away F x).card ≤ (n-1-k).choose (k-4) := by
  rcases le_total n (2*k^2) with h | h
  · exact medium_near_core hk hn h c F hs hi hb
  · rcases quadratic_core_cases hk h c F hs hi ht with ⟨x,hx⟩ | gap
    · exact ⟨x,(Nat.mul_le_mul_left 10 hx).trans (tail_below_budget hk h)⟩
    · omega

theorem competitive_small_core {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) (hb : c.family.card ≤ F.card) :
    ∃ x, 10*(away F x).card ≤ (n-1-k).choose (k-4) :=
  near_small_core hk hn c F hs hi ht (by omega)

/-- Theorem A(в), with the original absolute constants in both alternatives. -/
theorem quadratic_diversity_gap {n k : ℕ} (hk : 1000 ≤ k) (hn : 2*k^2 ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) :
    (∃ x, (away F x).card ≤ 1250000*(n-7).choose (k-7)) ∨
    F.card+k*(n-4).choose (k-4) < c.family.card := by
  rcases quadratic_core_cases hk hn c F hs hi ht with ⟨x,hx⟩ | h
  · left; refine ⟨x,hx.trans ?_⟩
    rw [peelingTail_next (by omega : 7 ≤ k)]
    have tail := peeling_tail_bound (by omega : 100 ≤ k) hn (by omega : 8 ≤ k)
    have ratio := Nat.add_one_mul_choose_eq (n-8) (k-8)
    have big := Nat.mul_le_mul_right k hk
    rw [Nat.pow_two] at hn
    rw [show n-8+1=n-7 by omega,show k-8+1=k-7 by omega] at ratio
    have grow : 1000*(n-8).choose (k-8) ≤ (n-7).choose (k-7) := by
      apply Nat.le_of_mul_le_mul_right (c := k-7) _ (by omega)
      rw [← ratio,show 1000*(n-8).choose (k-8)*(k-7)=(1000*(k-7))*(n-8).choose (k-8) by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [Nat.reducePow,Nat.reduceAdd] at tail ⊢
    omega
  · exact Or.inr h.1

end Tau4Covering
