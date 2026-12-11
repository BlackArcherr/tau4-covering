module

public import Tau4Covering.HalfGround
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Distance between two edges on a small ground (Lemma В.2)

After labelling the two edges 0 and 1, each of the four triples {0,1,i}
excludes its complement as a point type. For each of the sixteen choices
a nonnegative integer weight on the six rows gives the desired bound by
double counting. Only the six indices are enumerated. -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private def rowWeight (O : Finset (Fin 6)) (i : Fin 6) : ℕ :=
  match O.card with
  | 0 => if i=1 then 7 else 4
  | 1 => if i=1 then 9 else if i=0 ∨ i ∈ O then 0 else 6
  | 2 => if i=1 then 9 else if i=0 then 0 else if i ∈ O then 3 else 6
  | 3 => if i=0 then 1 else if i ∈ O then 4 else 7
  | _ => if i=0 then 0 else if i=1 then 3 else 6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_sum : ∀ O : Finset (Fin 6), 0 ∉ O → 1 ∉ O →
    ∑ i, rowWeight O i = 27 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_bound : ∀ O : Finset (Fin 6), 0 ∉ O → 1 ∉ O →
    ∀ S : Finset (Fin 6), S.card ≤ 3 →
    (∀ i : Fin 6, i ≠ 0 → i ≠ 1 → if i ∈ O then S ≠ {0,1,i}ᶜ else S ≠ {0,1,i}) →
    ∑ i ∈ S, rowWeight O i ≤ 12 + (if 1 ∈ S ∧ 0 ∉ S then 9 else 0) := by decide

variable {α : Type*} [DecidableEq α]

/-- The two distinguished edges of an indexed six-edge core satisfy the
integer form of the distance bound. -/
theorem six_index_distance (V : Finset α) (E : Fin 6 → Finset α) {k s : ℕ}
    (room : V.card ≤ 2*k+s) (sub : ∀ i, E i ⊆ V) (size : ∀ i, (E i).card=k)
    (inj : Function.Injective E) (hi : ((univ.image E : Family α) : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast (univ.image E) 3) : k ≤ 3*((E 1) \ (E 0)).card + 4*s := by
  let T (x : α) := univ.filter (fun i : Fin 6 => x ∈ E i)
  have memT (x : α) (i : Fin 6) : i ∈ T x ↔ x ∈ E i := by simp [T]
  let O := univ.filter (fun i : Fin 6 => i ≠ 0 ∧ i ≠ 1 ∧ ∃ x ∈ V, T x = {0,1,i})
  have h₀ : 0 ∉ O := by simp [O]
  have h₁ : 1 ∉ O := by simp [O]
  have sizeT (x : α) : (T x).card ≤ 3 := by
    have e : away (univ.image E) x = (univ.filter (fun i => x ∉ E i)).image E := by
      ext A
      simp only [mem_away,mem_image,mem_univ,true_and,mem_filter]
      grind
    have away₃ := three_away_of_intersecting hi ht x
    rw [e,card_image_of_injective _ inj] at away₃
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (fun i => x ∈ E i)
    simp only [card_univ,Fintype.card_fin] at h
    change (univ.filter (fun i => x ∈ E i)).card ≤ 3
    omega
  have compatible (x : α) (hx : x ∈ V) (i : Fin 6) (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) :
      if i ∈ O then T x ≠ {0,1,i}ᶜ else T x ≠ {0,1,i} := by
    split_ifs with h
    · obtain ⟨_,_,y,_,hy⟩ := (mem_filter.mp h).2
      intro hx'
      have cov : Covers (univ.image E) {x,y} := by
        intro A hA
        obtain ⟨j,_,rfl⟩ := mem_image.mp hA
        by_cases hj : j ∈ ({0,1,i} : Finset (Fin 6))
        · exact ⟨y,by simp,(memT y j).mp (hy ▸ hj)⟩
        · exact ⟨x,by simp,(memT x j).mp (hx' ▸ mem_compl.mpr hj)⟩
      have := ht _ cov
      have := card_le_two (a := x) (b := y)
      omega
    · intro he
      exact h (mem_filter.mpr ⟨mem_univ _,hi₀,hi₁,x,hx,he⟩)
  have count (i : Fin 6) : V.filter (fun x => x ∈ E i) = E i := by
    ext x; simp only [mem_filter]; exact and_iff_right_of_imp (@sub i x)
  have incidence (i : Fin 6) :
      (∑ x ∈ V, if x ∈ E i then rowWeight O i else 0) = k*rowWeight O i := by
    rw [← sum_filter,count,sum_const_nat (fun _ _ => rfl),size]
  have L : (∑ x ∈ V, ∑ i ∈ T x, rowWeight O i) = 27*k := by
    simp_rw [T,sum_filter]
    rw [sum_comm]
    simp_rw [incidence,← mul_sum,weight_sum O h₀ h₁,Nat.mul_comm k]
  have diff : V.filter (fun x => 1 ∈ T x ∧ 0 ∉ T x) = E 1 \ E 0 := by
    ext x; simp only [mem_filter,memT,mem_sdiff]; grind [sub 1]
  have h := sum_le_sum (s := V) (fun x hx => weight_bound O h₀ h₁ (T x) (sizeT x) (compatible x hx))
  rw [L,sum_add_distrib,← sum_filter,diff,sum_const_nat (fun _ _ => rfl),sum_const_nat (fun _ _ => rfl)] at h
  omega

/-- Lemma В.2 for any specified pair of distinct members, without an ordering
of the original family. -/
theorem six_edge_distance (V : Finset α) (F : Family α) {k s : ℕ}
    (room : V.card ≤ 2*k+s) (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F 3) (six : F.card=6)
    {A B : Finset α} (ha : A ∈ F) (hb : B ∈ F) (ne : A ≠ B) : k ≤ 3*distance A B+4*s := by
  let a : ↥F := ⟨A,ha⟩
  let b : ↥F := ⟨B,hb⟩
  let e := (Fintype.equivFinOfCardEq (by simpa using six : Fintype.card ↥F = 6)).symm
  let f := e.trans (Equiv.swap (e 0) a)
  have f₀ : f 0 = a := Equiv.swap_apply_left ..
  let g := f.trans (Equiv.swap (f 1) b)
  have g₁ : g 1 = b := Equiv.swap_apply_left ..
  have g₀ : g 0 = a := by
    change Equiv.swap (f 1) b (f 0) = a
    rw [Equiv.swap_apply_of_ne_of_ne (f.injective.ne (by decide)) (f₀ ▸ fun h => ne (congrArg Subtype.val h)),f₀]
  let E (i : Fin 6) := (g i).val
  have allE : univ.image E = F := by
    ext D
    constructor
    · rintro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (g j).property
    · intro h
      obtain ⟨j,hj⟩ := g.surjective (⟨D,h⟩ : ↥F)
      exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  have bound := six_index_distance V E room (fun i => sub _ (g i).property)
    (fun i => size (g i).property) (Subtype.val_injective.comp g.injective) (allE ▸ hi) (allE ▸ ht)
  simpa only [E,g₀,g₁,a,b,distance] using bound

/-- Corollary В.3. On 2k+s points the six families of avoided edges are
disjoint and the total loss is exactly six binomial layers. -/
theorem six_misses_exact (V : Finset α) (F : Family α) {k s : ℕ}
    (room : V.card ≤ 2*k+s) (hk : 7*s+4 ≤ k)
    (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    (hi : (F : Set (Finset α)).Intersecting) (ht : CoverAtLeast F 3) (six : F.card=6) :
    (misses V (k-1) F).card = 6*(V.card-k).choose (k-1) := by
  rw [misses_eq_biUnion,card_biUnion]
  · rw [sum_const_nat (fun A h => show ((V \ A).powersetCard (k-1)).card = (V.card-k).choose (k-1) by
      rw [card_powersetCard,card_sdiff_of_subset (sub A h),size h]),six]
  · intro A ha B hb ne
    change Disjoint ((V \ A).powersetCard (k-1)) ((V \ B).powersetCard (k-1))
    rw [Finset.disjoint_iff_inter_eq_empty,← card_eq_zero,avoiding_pair_card _ (sub A ha) (sub B hb),size ha]
    have h := six_edge_distance V F room sub size hi ht six ha hb ne
    change k ≤ 3*(B \ A).card+4*s at h
    exact Nat.choose_eq_zero_of_lt (by omega)

end Tau4Covering
