module

public import Tau4Covering.LinearTheorem
import Mathlib.Tactic.Ring

/-! # Exact constants in the linear-range cluster estimates -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

variable {α : Type*} [DecidableEq α]

private theorem choose_two_add (a b : ℕ) : (a+b).choose 2=a.choose 2+b.choose 2+a*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+(b+1)=(a+b)+1 by omega,Nat.choose_succ_succ' (a+b) 1,Nat.choose_succ_succ' b 1,ih]
    simp only [Nat.choose_one_right,Nat.mul_succ,Nat.reduceAdd]; omega

/-- Lemma Б.4. Only unordered pairs from distinct clusters can contribute
to the error. -/
theorem cluster_loss_pairs {V : Finset α} {r : ℕ} (C : Finset (Family α)) (q : ℕ)
    (hd : (C : Set (Family α)).PairwiseDisjoint id)
    (hcross : ∀ S ∈ C, ∀ T ∈ C, S ≠ T → ∀ A ∈ S, ∀ B ∈ T,
      ((V \ A).powersetCard r ∩ (V \ B).powersetCard r).card ≤ q) :
    ∑ S ∈ C, (misses V r S).card ≤ (misses V r (C.biUnion id)).card + (C.biUnion id).card.choose 2*q := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert S C hn ih =>
    let M := C.biUnion id
    have old := ih (fun _ hA _ hB ne => hd (mem_insert_of_mem hA) (mem_insert_of_mem hB) ne)
      (fun A hA B hB => hcross A (mem_insert_of_mem hA) B (mem_insert_of_mem hB))
    have dis : Disjoint S M := by
      apply disjoint_left.mpr; intro A ha ham
      obtain ⟨T,ht,hT⟩ := mem_biUnion.mp ham
      exact disjoint_left.mp (hd (mem_insert_self ..) (mem_insert_of_mem ht) (fun e => hn (e.symm ▸ ht))) ha hT
    have overlap := misses_inter_le (V := V) (r := r) (S := S) (T := M) q (by
      intro A ha B hb; obtain ⟨T,ht,hBT⟩ := mem_biUnion.mp hb
      exact hcross S (mem_insert_self ..) T (mem_insert_of_mem ht) (fun e => hn (e.symm ▸ ht)) A ha B hBT)
    have h := card_union_add_card_inter (misses V r S) (misses V r M)
    rw [sum_insert hn,biUnion_insert,id_eq]
    change _ ≤ (misses V r (S ∪ M)).card+ (S ∪ M).card.choose 2*q
    rw [misses_union,card_union_of_disjoint dis,choose_two_add,Nat.add_mul,Nat.add_mul]
    change _ ≤ (misses V r M).card+M.card.choose 2*q at old
    omega

/-- The factor 4·10⁻⁶ in Lemma Б.4 at 399 edges. -/
theorem cluster_cross_error {k n m : ℕ} (hk : 1000 ≤ k) (lo : 3*k-2 ≤ n) (hi : n ≤ 12*k) (hm : m ≤ 399) :
    250000*(m.choose 2*(n-1-k-251).choose (k-1)) < (n-1-k).choose (k-1) := by
  let b := n-1-k
  let U := b.choose (k-1)
  let Q := (b-251).choose (k-1)
  have ps : 0<U := Nat.choose_pos (by dsimp [b]; omega)
  have decay := avoidance_decay_scaled (b := b) (r := k-1) (A := 10000) (B := 9092) (by omega)
    (by decide) (by dsimp [b]; omega) 251
  change 10000^251*Q ≤ 9092^251*U at decay
  have num : 20000000000*(9092:ℕ)^251 < 10000^251 := by decide
  have bnd : 20000000000*Q < U := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10000^251)
    calc _ = 20000000000*(10000^251*Q) := by ring
         _ ≤ 20000000000*(9092^251*U) := Nat.mul_le_mul_left _ decay
         _ = (20000000000*9092^251)*U := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right num ps
  have limit := Nat.choose_le_choose 2 hm
  change m.choose 2 ≤ 79401 at limit
  have prod := Nat.mul_le_mul_right Q limit
  change 250000*(m.choose 2*Q)<U; omega

private theorem consecutive_overlap {V : Finset α} (X Y Z : Block α) {k : ℕ} (hk : 2 ≤ k)
    (sx : X.pts.card=k-1) (sy : Y.pts.card=k-1) (xV : X.pts ⊆ V) (yV : Y.pts ⊆ V) (zV : Z.pts ⊆ V)
    (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts) :
    (misses V (k-1) (Config.edges X Y) ∩ misses V (k-1) (Config.edges Y Z)).card ≤
      4*(V.card-k-(k-1)).choose (k-1) := by
  let Q := (V.card-k-(k-1)).choose (k-1)
  have bound (y z : α) (hy : y ∈ Y.pts) (hz : z ∈ Z.pts) :
      ((V \ insert y X.pts).powersetCard (k-1) ∩ (V \ insert z Y.pts).powersetCard (k-1)).card = Q := by
    have a := insert_subset (yV hy) xV; have b := insert_subset (zV hz) yV
    have ca : (insert y X.pts).card=k := by rw [card_insert_of_notMem (fun h => disjoint_left.mp xy h hy),sx]; omega
    have cb : (insert z Y.pts).card=k := by rw [card_insert_of_notMem (fun h => disjoint_left.mp yz h hz),sy]; omega
    have c : insert z Y.pts ∩ insert y X.pts={y} := by
      ext w; simp only [mem_inter,mem_insert,mem_singleton]
      have hxy := disjoint_left.mp xy; have hzx := disjoint_left.mp zx
      grind
    have d := card_sdiff_add_card_inter (insert z Y.pts) (insert y X.pts)
    rw [c,card_singleton,cb] at d
    rw [avoiding_pair_card _ a b,ca,show (insert z Y.pts \ insert y X.pts).card=k-1 by omega]
  have prices := misses_inter_le (V := V) (r := k-1) (S := Config.edges X Y) (T := Config.edges Y Z) Q (by
    intro A ha B hb
    simp only [Config.edges,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    exacts [(bound _ _ Y.hp Z.hp).le,(bound _ _ Y.hp Z.hq).le,(bound _ _ Y.hq Z.hp).le,(bound _ _ Y.hq Z.hq).le])
  have ca : (Config.edges X Y).card ≤ 2 := card_le_two
  have cb : (Config.edges Y Z).card ≤ 2 := card_le_two
  exact prices.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul ca cb))

/-- Lemma Б.1 in unnormalized natural numbers. The nominal value is
3(U+W)=(6−3q)U and the actual loss is smaller by less than 10⁻³⁸ U. -/
theorem Config.reference_loss_error {n k : ℕ} (c : Config (Fin n) k) (hk : 1000 ≤ k)
    (lo : 3*k-2 ≤ n) (hi : n ≤ 12*k) :
    let V := (univ : Finset (Fin n)).erase c.center
    let b := n-1-k
    let U := b.choose (k-1)
    let W := (b-1).choose (k-2)
    let L := (misses V (k-1) c.core).card
    L ≤ 3*(U+W) ∧ 10^38*(3*(U+W)) < 10^38*L+U := by
  let V := (univ : Finset (Fin n)).erase c.center
  let b := n-1-k
  let U := b.choose (k-1)
  let W := (b-1).choose (k-2)
  let Q := (b-(k-1)).choose (k-1)
  let X := misses V (k-1) (Config.edges c.X c.Y)
  let Y := misses V (k-1) (Config.edges c.Y c.Z)
  let Z := misses V (k-1) (Config.edges c.Z c.X)
  have v : V.card=n-1 := by simp [V,card_erase_of_mem]
  have base {D : Finset (Fin n)} (h : c.center ∉ D) : D ⊆ V := subset_erase.mpr ⟨subset_univ _,h⟩
  have box (A B : Block (Fin n)) (sa : A.pts.card=k-1) (aV : A.pts ⊆ V) (bV : B.pts ⊆ V) (dis : Disjoint A.pts B.pts) :
      (misses V (k-1) (Config.edges A B)).card=U+W := by
    have h := pair_loss A B (by omega) sa aV bV dis
    rwa [v] at h
  have xc : X.card=U+W := box _ _ c.sizes.1 (base c.outside.1) (base c.outside.2.1) c.xy
  have yc : Y.card=U+W := box _ _ c.sizes.2.1 (base c.outside.2.1) (base c.outside.2.2) c.yz
  have zc : Z.card=U+W := box _ _ c.sizes.2.2 (base c.outside.2.2) (base c.outside.1) c.zx
  have xy := consecutive_overlap c.X c.Y c.Z (by omega) c.sizes.1 c.sizes.2.1 (base c.outside.1) (base c.outside.2.1)
    (base c.outside.2.2) c.xy c.yz c.zx
  have yz := consecutive_overlap c.Y c.Z c.X (by omega) c.sizes.2.1 c.sizes.2.2 (base c.outside.2.1) (base c.outside.2.2)
    (base c.outside.1) c.yz c.zx c.xy
  have zx := consecutive_overlap c.Z c.X c.Y (by omega) c.sizes.2.2 c.sizes.1 (base c.outside.2.2) (base c.outside.1)
    (base c.outside.2.1) c.zx c.xy c.yz
  rw [v] at xy yz zx
  change (X ∩ Y).card ≤ 4*Q at xy
  change (Y ∩ Z).card ≤ 4*Q at yz
  change (Z ∩ X).card ≤ 4*Q at zx
  have h₁ := card_union_add_card_inter X Y
  have h₂ := card_union_add_card_inter (X ∪ Y) Z
  rw [union_inter_distrib_right,inter_comm X Z] at h₂
  have h₃ := card_union_le (Z ∩ X) (Y ∩ Z)
  have defn : misses V (k-1) c.core=X ∪ Y ∪ Z := by rw [Config.core,misses_union,misses_union]
  have ps : 0<U := Nat.choose_pos (by dsimp [b]; omega)
  have decay := avoidance_decay (b := b) (r := k-1) (by omega) (by dsimp [b]; omega) 999
  have mono := Nat.choose_le_choose (k-1) (show b-(k-1) ≤ b-999 by omega)
  change Q ≤ _ at mono
  have d := (Nat.mul_le_mul_left (100^999) mono).trans decay
  change 100^999*Q ≤ 91^999*U at d
  have num : 10^38*12*(91:ℕ)^999 < 100^999 := by decide
  have little : 10^38*(12*Q)<U := by
    apply Nat.lt_of_mul_lt_mul_left (a := 100^999)
    calc _ = (10^38*12)*(100^999*Q) := by ring
         _ ≤ (10^38*12)*(91^999*U) := Nat.mul_le_mul_left _ d
         _ = (10^38*12*91^999)*U := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right num ps
  change (misses V (k-1) c.core).card ≤ 3*(U+W) ∧ _
  rw [defn]; change _ ≤ 3*(U+W) ∧ 10^38*(3*(U+W)) < 10^38*(X ∪ Y ∪ Z).card+U
  have a := card_union_le X Y; have b₀ := card_union_le (X ∪ Y) Z
  omega

/-- Lemma Б.12 over critical cores of arbitrary cardinality. -/
theorem linear_all_critical_gap {n k : ℕ} (hk : 1000 ≤ k) (lo : 3*k-2 ≤ n) (hi : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n)) (hc : Critical M 3)
    (sz : (M : Set (Finset (Fin n))).Sized k) (inter : (M : Set (Finset (Fin n))).Intersecting)
    (out : ∀ A ∈ M, x ∉ A) (none : ¬∃ d : Config (Fin n) k, d.center=x ∧ d.core=M) :
    2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1) ≤
      2000*(misses (univ.erase x) (k-1) M).card := by
  by_cases small : M.card < 400
  · exact linear_critical_gap hk lo hi c x M small hc sz inter out none
  · exact large_critical_loss hk lo hi c x M hc sz out (by omega)

end Tau4Covering
