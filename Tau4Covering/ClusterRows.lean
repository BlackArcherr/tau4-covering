module

public import Tau4Covering.ClusterTable

/-! # The loss in each of the seven nonreference cases of Lemma Б.12 -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

private theorem one_summand (C : Finset α) (L : α → ℕ) {u : ℕ} (h : ∀ a ∈ C, u≤L a)
    {a : α} (ha : a ∈ C) : (C.card-1)*u+L a ≤ ∑ j ∈ C,L j := by
  have rest := sum_le_sum (s := C.erase a) (fun j hj => h j (mem_erase.mp hj).2)
  rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem ha] at rest
  rw [← sum_erase_add _ L ha]
  omega

private theorem two_summands (C : Finset α) (L : α → ℕ) {u : ℕ} (h : ∀ a ∈ C, u≤L a)
    {a b : α} (ha : a ∈ C) (hb : b ∈ C) (ne : a≠b) :
    (C.card-2)*u+L a+L b ≤ ∑ j ∈ C,L j := by
  have m := one_summand (C.erase a) L (fun j hj => h j (mem_erase.mp hj).2) (mem_erase.mpr ⟨ne.symm,hb⟩)
  rw [card_erase_of_mem ha,show C.card-1-1=C.card-2 by omega] at m
  rw [← sum_erase_add _ L ha]; omega

structure ClusterRowGaps {α : Type*} [DecidableEq α] (C : Finset (Family α)) (V : Finset α) (k : ℕ)
    (gap : ℕ → Prop) : Prop where
  five : 5≤C.card → gap 490000
  fourTwo : C.card=4 → ∀ S ∈ C, ∀ T ∈ C, S≠T → 2≤S.card → 2≤T.card → gap 490000
  fourSingle : C.card=4 → ∀ S ∈ C, 2≤S.card → ¬UnitPair S → gap 240000
  threeMany : C.card=3 → (∀ S ∈ C, 2≤S.card) → (¬∀ S ∈ C, UnitPair S) → gap 8000
  threeFar : C.card=3 → ∀ T ∈ C, ∀ R ∈ C, T≠R → FarPair T → FarPair R → gap 200000
  threeOffList : C.card=3 → ∀ S T R, C={S,T,R} → S.card=1 → T.card=2 → OffList R → gap 740
  threeLarge : C.card=3 → ∀ S T R, C={S,T,R} → 3≤T.card → 3≤R.card →
    ¬(StarTriple V k T ∧ StarTriple V k R) → gap 8000

/-- All reported decimal differences, in millionths of the exact layer U. -/
theorem critical_cluster_rows {k n : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (C : Finset (Family (Fin n)))
    (crit : Critical M 3) (rank : (M : Set (Finset (Fin n))).Sized k)
    (inter : (M : Set (Finset (Fin n))).Intersecting) (outside : ∀ A ∈ M, x ∉ A) (few : M.card≤399)
    (eq : C.biUnion id=M) (dis : (C : Set (Family (Fin n))).PairwiseDisjoint id)
    (ne : ∀ S ∈ C, S.Nonempty)
    (sep : ∀ S ∈ C, ∀ T ∈ C, S≠T → ∀ A ∈ S, ∀ B ∈ T, 250<(A \ B).card) :
    let V := (univ : Finset (Fin n)).erase x
    let U := (n-1-k).choose (k-1)
    let L₀ := (misses (univ.erase c.center) (k-1) c.core).card
    ClusterRowGaps C V k (fun ppm => 1000000*L₀+ppm*U < 1000000*(misses V (k-1) M).card) := by
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k; let r := k-1
  let U := b.choose r; let W := (b-1).choose (r-1); let E := (b-2).choose (r-2)
  let I := (b-3).choose (r-3); let Q := (b-3).choose r; let B := 3*(U+W)
  let L (S : Family (Fin n)) := (misses V r S).card
  let ref := (misses (univ.erase c.center) r c.core).card
  let gap (ppm : ℕ) := 1000000*ref+ppm*U < 1000000*L M
  change ClusterRowGaps C V k gap
  have inc (S) (hs : S ∈ C) : S ⊆ M := fun _ h => eq ▸ mem_biUnion.mpr ⟨S,hs,h⟩
  have sup (A) (h : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,outside _ h⟩
  have v : V.card=n-1 := by simp [V,card_erase_of_mem]
  have p (S) (hs : S ∈ C) : ClusterPrices S M.card (L S) U W E I (StarTriple V k S) :=
    cluster_prices_general (by omega) lo x M S inter crit rank outside (inc _ hs) (ne _ hs)
  have base (S) (hs : S ∈ C) := (p S hs).base
  have overlap := cluster_loss_pairs (V := V) (r := r) C ((b-251).choose r) dis (by
    intro S hS T hT diff A hA B hB
    rw [avoiding_pair_card _ (sup _ (inc _ hS hA)) (sup _ (inc _ hT hB)),rank (inc _ hS hA),v]
    exact Nat.choose_le_choose _ (by have := sep T hT S hS diff.symm B hB A hA; dsimp [b]; omega))
  rw [eq] at overlap
  change (∑ S ∈ C,L S) ≤ L M+M.card.choose 2*(b-251).choose r at overlap
  have err := cluster_cross_error hk lo hi few
  change 250000*(M.card.choose 2*(b-251).choose r)<U at err
  have upper := c.misses_upper (by omega)
  change ref≤B at upper
  have finish {a z : ℕ} (num : 1000000*B+(a+4)*U < 1000000*z) (estimate : z≤∑ S ∈ C,L S) : gap a := by
    rw [Nat.add_mul] at num
    dsimp [gap]; omega
  obtain ⟨f₁,f₂,f₃,f₄,f₅,f₆,f₇⟩ := critical_table_numbers hk lo hi
  change 1000000*B+490004*U < 1000000*(5*U) at f₁
  change 1000000*B+490004*U < 1000000*(4*U+2*W) at f₂
  change 1000000*B+240004*U < 1000000*(4*U+W+E) at f₃
  change 1000000*B+8004*U < 1000000*(B+E) at f₄ f₇
  change 1000000*B+200004*U+2000000*Q < 1000000*(5*U) at f₅
  change 1000000*B+744*U < 1000000*(B+I) at f₆
  have split (S T R) (eq : C={S,T,R}) (three : C.card=3) (g : Family (Fin n) → ℕ) :
      ∑ J ∈ C,g J = g S+(g T+g R) := by
    have d := card_triple_eq_three_iff.mp (eq ▸ three)
    have ns : S ∉ ({T,R} : Finset _) := by simp [d.1,d.2.1]
    have nt : T ∉ ({R} : Finset _) := by simp [d.2.2]
    rw [eq,sum_insert ns,sum_insert nt,sum_singleton]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro hn
    have m := sum_le_sum (s := C) base
    rw [sum_const_nat (fun _ _ => rfl)] at m
    exact finish f₁ ((Nat.mul_le_mul_right _ hn).trans m)
  · intro four S hs T ht diff s t
    have m := two_summands C L base hs ht diff
    rw [four] at m; have := (p S hs).pair s; have := (p T ht).pair t
    exact finish f₂ (by omega)
  · intro four S hs two off
    have m := one_summand C L base hs
    rw [four] at m; have := (p S hs).notUnit two off
    exact finish f₃ (by omega)
  · intro three all many
    push Not at many; obtain ⟨S,hs,ns⟩ := many
    have m := one_summand C L (fun T h => (p T h).pair (all T h)) hs
    rw [three] at m; have := (p S hs).notUnit (all _ hs) ns
    exact finish f₄ (by dsimp [B]; omega)
  · intro three T ht R hr diff t z
    have pair (S) (hS : S ∈ C) (far : FarPair S) : 2*U≤L S+Q := by
      obtain ⟨A,B,d,e⟩ := card_eq_two.mp far.1
      have ha : A ∈ S := by simp [e]
      have hb : B ∈ S := by simp [e]
      have both := pair_loss_identity (r := r) (sup _ (inc _ hS ha)) (sup _ (inc _ hS hb))
        (rank (inc _ hS ha)) (rank (inc _ hS hb))
      rw [v,← e] at both
      have ds := far.2 A ha B hb d; change 3≤(B \ A).card at ds
      have w := Nat.choose_le_choose r (show b-(B \ A).card≤b-3 by omega)
      change L S+(b-(B \ A).card).choose r=2*U at both
      dsimp [Q]; omega
    have m := two_summands C L base ht hr diff
    rw [three] at m
    have a := pair _ ht t; have a' := pair _ hr z
    dsimp [gap]; omega
  · intro three S T R e s t off
    have sm : S ∈ C := by simp [e]
    have tm : T ∈ C := by simp [e]
    have rm : R ∈ C := by simp [e]
    have cs := card_biUnion dis
    rw [eq] at cs
    change M.card=∑ J ∈ C,J.card at cs
    rw [split _ _ _ e three (fun J => J.card)] at cs
    have m := split _ _ _ e three L
    have st := base _ sm; have tt := (p T tm).pair (by omega)
    have rr : U+2*W+I≤L R := by
      rcases off with h|⟨h,_⟩
      · exact (p R rm).four h
      · exact (p R rm).sixTriple (by omega) (by omega)
    exact finish f₆ (by dsimp [B]; omega)
  · intro three S T R e tt rr notboth
    have sm : S ∈ C := by simp [e]
    have tm : T ∈ C := by simp [e]
    have rm : R ∈ C := by simp [e]
    have m := split _ _ _ e three L
    have st := base _ sm; have t := (p T tm).triple tt; have r₀ := (p R rm).triple rr
    apply finish f₇
    by_cases h : StarTriple V k T
    · have := (p R rm).beyondStar rr (fun r => notboth ⟨h,r⟩); dsimp [B]; omega
    · have := (p T tm).beyondStar tt h; dsimp [B]; omega

end Tau4Covering
