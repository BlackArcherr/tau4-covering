module

public import Tau4Covering.Peeling
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The discarded layers in the large-ground small-core estimate -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Members of F which contain none of the remaining generators. -/
noncomputable def uncovered (F G : Family α) : Family α :=
  F.filter (fun E => ¬ ∃ A ∈ G, A ⊆ E)

private theorem discard_layer {F G R W : Family α} (gen : GeneratedBy G (R ∪ W)) :
    uncovered F R ⊆ uncovered F G ∪ W.biUnion (extensions F) := by
  intro E he
  obtain ⟨hF, hR⟩ := mem_filter.mp he
  by_cases hg : ∃ A ∈ G, A ⊆ E
  · obtain ⟨A,ha,hA⟩ := hg
    obtain ⟨D,hd,hD⟩ := gen A ha
    rcases mem_union.mp hd with hr | hw
    · exact False.elim (hR ⟨D,hr,hD.trans hA⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨D,hw,mem_extensions.mpr ⟨hF,hD.trans hA⟩⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hF,hg⟩)

theorem extensions_binom {V A : Finset α} {F : Family α} {k : ℕ}
    (hF : F ⊆ V.powersetCard k) (hA : A ⊆ V) (hk : A.card ≤ k) :
    (extensions F A).card ≤ (V.card-A.card).choose (k-A.card) := by
  have incl := filter_subset_filter (A ⊆ ·) hF
  have h := card_le_card incl
  rwa [card_filter_powersetCard_subset _ _ _ hA hk] at h

/-- Cost of all ranks from m up to k, counted on a uniform ambient layer. -/
def peelingTail (n k m : ℕ) : ℕ :=
  ∑ j ∈ (range (k+1)).filter (m ≤ ·), j^j*(n-j).choose (k-j)

theorem peelingTail_next {n k m : ℕ} (hm : m ≤ k) :
    peelingTail n k m = m^m*(n-m).choose (k-m) + peelingTail n k (m+1) := by
  have eq : (range (k+1)).filter (m ≤ ·) = insert m ((range (k+1)).filter (m+1 ≤ ·)) := by
    ext j; simp only [mem_filter,mem_range,mem_insert]; omega
  unfold peelingTail
  rw [eq,sum_insert (by simp)]

/-- Iterate A.3 down to rank m-1. The loss of generators is recorded as a
bound on the number of original edges they fail to generate. -/
theorem peel_to_rank (V : Finset α) (F : Family α) {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hi : (F : Set (Finset α)).Intersecting) (hF : F ⊆ V.powersetCard k) :
    ∃ R : Family α, (R : Set (Finset α)).Intersecting ∧
      (∀ A ∈ R, A ⊆ V ∧ A.card < m) ∧ (∀ b, (R.filter (fun A => A.card=b)).card ≤ m^b) ∧
      (∀ x, {x} ∈ R → R={{x}}) ∧ (uncovered F R).card ≤ peelingTail V.card k m := by
  have step (i : ℕ) (hmi : m ≤ i) (hik : i ≤ k) (G : Family α)
      (hG : (G : Set (Finset α)).Intersecting) (hV : ∀ A ∈ G, A ⊆ V)
      (hsize : ∀ A ∈ G, A.card ≤ i) (hcost : (uncovered F G).card ≤ peelingTail V.card k (i+1)) :
      ∃ R : Family α, (R : Set (Finset α)).Intersecting ∧
        (∀ A ∈ R, A ⊆ V ∧ A.card < m) ∧ (∀ b, (R.filter (fun A => A.card=b)).card ≤ m^b) ∧
        (∀ x, {x} ∈ R → R={{x}}) ∧ (uncovered F R).card ≤ peelingTail V.card k m := by
    induction i generalizing G with
    | zero => omega
    | succ i ih =>
      obtain ⟨R,W,hgen,hR,rankR,rankW,hW,counts,single⟩ := peel_step V G (i+1) hG hV hsize
      have hw (A) (ha : A ∈ W) :
          (extensions F A).card ≤ (V.card-(i+1)).choose (k-(i+1)) := by
        obtain ⟨hAV,hc⟩ := rankW A ha
        simpa [hc] using extensions_binom hF hAV (hc.trans_le hik)
      have union := (card_le_card (discard_layer (F := F) hgen)).trans (card_union_le ..)
      have hsum := card_biUnion_le.trans ((sum_le_sum hw).trans_eq (sum_const_nat (fun _ _ => rfl)))
      have mult := Nat.mul_le_mul_right ((V.card-(i+1)).choose (k-(i+1))) hW
      have hc : (uncovered F R).card ≤ peelingTail V.card k (i+1) := by
        rw [peelingTail_next hik]; omega
      by_cases eq : m=i+1
      · subst m; exact ⟨R,hR,rankR,counts,single,hc⟩
      · exact ih (by omega) (by omega) R hR (fun A ha => (rankR A ha).1)
          (fun A ha => by have := (rankR A ha).2; omega) hc
  have zero : uncovered F F = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro E he
    obtain ⟨hE,hn⟩ := mem_filter.mp he
    exact hn ⟨E,hE,Subset.rfl⟩
  exact step k hmk le_rfl F hi (fun A ha => (mem_powersetCard.mp (hF ha)).1)
    (fun A ha => (mem_powersetCard.mp (hF ha)).2.le) (by simp [zero])

end Tau4Covering
