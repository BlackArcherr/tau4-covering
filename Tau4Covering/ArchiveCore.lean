module

public import Tau4Covering.SmallCore
import Mathlib.Tactic.Ring

/-! # The two core bounds used by the exact arithmetic checker -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- An intersecting reduced family without a common point has at most seven
two-element edges if all its members have size at most seven. -/
theorem reduced_pairs (R : Family α) (inter : (R : Set (Finset α)).Intersecting)
    (rank : ∀ A ∈ R, A.card ≤ 7) (no : ∀ x, ∃ E ∈ R, x ∉ E) :
    (R.filter (fun A => A.card=2)).card ≤ 7 := by
  let S := R.filter (fun A => A.card=2)
  change S.card≤7
  by_cases small : S.card ≤ 1
  · omega
  obtain ⟨P,hP,Q,hQ,ne⟩ := one_lt_card.mp (by omega : 1<S.card)
  have size {A} (h : A ∈ S) : A.card=2 := (mem_filter.mp h).2
  obtain ⟨x,xp,xq⟩ := not_disjoint_iff.mp (inter (mem_filter.mp hP).1 (mem_filter.mp hQ).1)
  have name {T : Finset α} (two : T.card=2) (hx : x ∈ T) : ∃ a, a≠x ∧ T={x,a} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp (show (T.erase x).card=1 by rw [card_erase_of_mem hx,two])
    have hn := notMem_erase x T
    rw [ha] at hn
    exact ⟨a,fun e => hn (e ▸ mem_singleton_self _),by rw [← ha,insert_erase hx]⟩
  obtain ⟨a,ax,p⟩ := name (size hP) xp
  obtain ⟨b,bx,q⟩ := name (size hQ) xq
  have ab : a≠b := fun e => ne (by rw [p,q,e])
  have other {A} (h : A ∈ S) (xn : x ∉ A) : A={a,b} := by
    have meet {B z} (bS : B ∈ S) (e : B={x,z}) : z ∈ A := by
      obtain ⟨w,hw,ha⟩ := not_disjoint_iff.mp (inter (mem_filter.mp bS).1 (mem_filter.mp h).1)
      rw [e] at hw; rcases mem_insert.mp hw with rfl|hs; exacts [False.elim (xn ha),mem_singleton.mp hs ▸ ha]
    exact (eq_of_subset_of_card_le (insert_subset (meet hP p) (singleton_subset_iff.mpr (meet hQ q)))
      (by rw [card_pair ab,size h])).symm
  by_cases third : {a,b} ∈ S
  · have sub : S ⊆ {P,Q,{a,b}} := by
      intro A h
      by_cases xn : x∈A
      · obtain ⟨w,hw,eq⟩ := name (size h) xn
        obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (inter (mem_filter.mp h).1 (mem_filter.mp third).1)
        rw [eq] at hz
        have wz : z=w := by rcases mem_insert.mp hz with rfl|hs; simp [Ne.symm ax,Ne.symm bx] at hz'; exact mem_singleton.mp hs
        rw [wz] at hz'
        rcases mem_insert.mp hz' with rfl|hb
        · simp [eq,p]
        · obtain rfl := mem_singleton.mp hb; simp [eq,q]
      · simp [other h xn]
    exact (card_le_card sub).trans (card_le_three.trans (by decide))
  · obtain ⟨E,hE,noX⟩ := no x
    have inc : S ⊆ E.image (fun z => ({x,z} : Finset α)) := by
      intro A h
      have xA : x∈A := by by_contra xn; exact third (other h xn ▸ h)
      obtain ⟨a,_,eq⟩ := name (size h) xA
      obtain ⟨z,hz,ze⟩ := not_disjoint_iff.mp (inter (mem_filter.mp h).1 hE)
      rw [eq] at hz
      have eq' := (mem_insert.mp hz).resolve_left (fun he => noX (he ▸ ze))
      exact mem_image.mpr ⟨a,mem_singleton.mp eq' ▸ ze,eq.symm⟩
    exact (card_le_card inc).trans (card_image_le.trans (rank _ hE))

theorem archive_tail {n k : ℕ} (hk : 100≤k) (hn : 2*k^2≤n) :
    peelingTail n k 7 ≤ 1264200*(n-7).choose (k-7) := by
  rw [peelingTail_next (by omega : 7≤k)]
  have rem := peeling_tail_bound hk hn (by omega : 8≤k)
  have ratio := Nat.add_one_mul_choose_eq (n-8) (k-8)
  have kk := Nat.mul_le_mul_right k hk; rw [Nat.pow_two] at hn
  rw [show n-8+1=n-7 by omega,show k-8+1=k-7 by omega] at ratio
  have big : 180*(n-8).choose (k-8) ≤ (n-7).choose (k-7) := by
    apply Nat.le_of_mul_le_mul_right (c := k-7) _ (by omega)
    rw [← ratio,show 180*(n-8).choose (k-8)*(k-7)=(180*(k-7))*(n-8).choose (k-8) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [Nat.reducePow,Nat.reduceAdd] at rem ⊢
  omega

/-- An unconditional peeling alternative, retaining the rank-five, six,
and seven binomial layers separately. -/
theorem archive_core_cases {n k : ℕ} (hk : 100 ≤ k) (hn : 2*k^2 ≤ n) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized k) (inter : (F : Set (Finset (Fin n))).Intersecting)
    (cov : CoverAtLeast F 4) :
    (∃ x, (away F x).card ≤ 1264200*(n-7).choose (k-7)) ∨
    F.card ≤ (7*k^2+343*k+2401)*(n-4).choose (k-4) +
      16807*(n-5).choose (k-5)+117649*(n-6).choose (k-6)+1264200*(n-7).choose (k-7) := by
  let V := (univ : Finset (Fin n))
  have sF : F ⊆ V.powersetCard k := fun A h => mem_powersetCard.mpr ⟨subset_univ A,sz h⟩
  obtain ⟨R,iR,rR,cR,_,tr⟩ := peel_to_rank V F (by decide : 1≤7) (by omega) inter sF
  have v : V.card=n := by simp [V]
  rw [v] at tr
  have tail := tr.trans (archive_tail hk hn)
  by_cases common : ∃ x, ∀ E ∈ R, x ∈ E
  · obtain ⟨x,hx⟩ := common
    left; refine ⟨x,(card_le_card ?_).trans tail⟩
    intro E h
    obtain ⟨hF,miss⟩ := mem_away.mp h
    exact mem_filter.mpr ⟨hF,fun ⟨A,hA,hAE⟩ => miss (hAE (hx _ hA))⟩
  right
  push Not at common
  let L (j : ℕ) := R.filter (fun A => A.card=j)
  let ext (j : ℕ) := (L j).biUnion (extensions F)
  let B := (n-4).choose (k-4)
  have pairs := reduced_pairs R iR (fun A h => (rR A h).2.le) common
  change (L 2).card≤7 at pairs
  have branch (j) (sm : j≤3) :
      (ext j).card ≤ (L j).card*(k^(4-j)*B) := by
    have h := card_biUnion_le.trans (sum_le_sum (s := L j) (fun A h => by
      obtain ⟨ha,e⟩ := mem_filter.mp h
      have b := uniform_extensions_bound V F sz (fun _ _ => subset_univ _) inter cov (by omega) le_rfl A (by omega : A.card≤4)
      simpa only [v,e] using b))
    exact h.trans_eq (sum_const_nat (fun _ _ => rfl))
  have layer (j : ℕ) (sm : j≤k) : (ext j).card ≤ 7^j*(n-j).choose (k-j) := by
    have h := card_biUnion_le.trans (sum_le_sum (s := L j) (fun A h => by
      obtain ⟨_,eq⟩ := mem_filter.mp h
      have b := extensions_binom sF (subset_univ A) (by omega : A.card≤k); simpa only [v,eq] using b))
    exact (h.trans_eq (sum_const_nat (fun _ _ => rfl))).trans (Nat.mul_le_mul_right _ (cR j))
  have s₂ := (branch 2 (by decide)).trans (Nat.mul_le_mul_right _ pairs)
  have s₃ := (branch 3 (by decide)).trans (Nat.mul_le_mul_right _ (cR 3))
  have s₄ := layer 4 (by omega); have s₅ := layer 5 (by omega); have s₆ := layer 6 (by omega)
  have inc : F ⊆ uncovered F R ∪ (range 5).biUnion (fun j => ext (j+2)) := by
    intro E he
    by_cases h : ∃ A ∈ R, A ⊆ E
    · obtain ⟨A,hA,hAE⟩ := h
      have no₁ : A.card≠1 := by
        intro eq; obtain ⟨x,xe⟩ := card_eq_one.mp eq
        obtain ⟨Q,hQ,n⟩ := common x
        obtain ⟨w,hw,hwQ⟩ := not_disjoint_iff.mp (iR hA hQ)
        exact n (mem_singleton.mp (xe ▸ hw) ▸ hwQ)
      have no₀ : A.card≠0 := fun h => iR.ne_bot hA (card_eq_zero.mp h)
      have bound := (rR A hA).2
      exact mem_union_right _ (mem_biUnion.mpr ⟨A.card-2,mem_range.mpr (by omega),mem_biUnion.mpr
        ⟨A,mem_filter.mpr ⟨hA,by omega⟩,mem_extensions.mpr ⟨he,hAE⟩⟩⟩)
    · apply mem_union_left
      exact mem_filter.mpr ⟨he,h⟩
  have upper := (card_le_card inc).trans (card_union_le ..)
  have sum := card_biUnion_le (s := range 5) (t := fun j => ext (j+2))
  simp [sum_range_succ] at sum
  simp only [Nat.reducePow,Nat.reduceSub,Nat.pow_one] at s₂ s₃ s₄ s₅ s₆
  change (ext 4).card ≤ 2401*B at s₄
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 7,Nat.mul_assoc 343]
  change F.card ≤ (7*(k^2*B)+343*(k*B)+2401*B)+_+_+_
  omega

end Tau4Covering
