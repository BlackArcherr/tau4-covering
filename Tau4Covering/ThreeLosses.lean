module

public import Tau4Covering.CountingScheme

/-! # Exact two-level accounting for the three losses in the transversal bound -/

@[expose] public section
namespace Tau4Covering
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

def cellLoss (W : Finset α) (E : Finset α) (s k : ℕ) :=
  boxCount W.card s [k] - boxCount W.card s [(E ∩ W).card]

noncomputable def rejected (W : Finset α) (H : Family α) (E : Finset α) (s : ℕ) :=
  coversOf W s {E ∩ W} \ coversOf W s H

theorem cell_account (W : Finset α) (H : Family α) (E : Finset α) (s k : ℕ)
    (mem : E ∈ H) (cap : E.card ≤ k) :
    (coversOf W s H).card + cellLoss W E s k + (rejected W H E s).card = boxCount W.card s [k] := by
  have sub : coversOf W s H ⊆ coversOf W s {E ∩ W} := by
    intro P h
    obtain ⟨inc,sz,cov⟩ := mem_coversOf.mp h
    refine mem_coversOf.mpr ⟨inc,sz,?_⟩
    intro A hA
    obtain rfl := mem_singleton.mp hA
    obtain ⟨x,hx,he⟩ := cov E mem
    exact ⟨x,hx,mem_inter.mpr ⟨he,inc hx⟩⟩
  have cnt := card_disjoint_blocks W [E ∩ W] s (by simp) (by simp)
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil] at cnt
  have mono := box_mono_blocks W.card s (List.Forall₂.cons
    ((card_le_card (inter_subset_left (s₁:=E) (s₂:=W))).trans cap) .nil)
  have diff := card_sdiff_add_card_eq_card sub
  unfold cellLoss rejected
  omega

noncomputable def rowLoss (W : Finset α) (H : Family α) (ys : List α)
    (E : Fin ys.length → Finset α) (s k : ℕ) :=
  boxCount (W.card-ys.length) (s+1) [k-ys.length,k] +
    ∑ i : Fin ys.length,
      (cellLoss (rowGround W ys i) (E i) s k +
       (rejected (rowGround W ys i) (away H ys[i.val]) (E i) s).card)

theorem row_account (W : Finset α) (H : Family α) (ys : List α)
    (E : Fin ys.length → Finset α) (s k : ℕ)
    (nodup : ys.Nodup) (bound : ys.length ≤ k) (B : Finset α) (hb : B ∈ H)
    (points : ys.toFinset=B ∩ W) (mem : ∀ i, E i ∈ away H ys[i.val]) (cap : ∀ i, (E i).card≤k) :
    (coversOf W (s+1) H).card + rowLoss W H ys E s k = boxCount W.card (s+1) [k,k] := by
  have sub : ys.toFinset ⊆ W := points ▸ inter_subset_right
  have emp : ¬ (B ∩ (W \ ys.toFinset)).Nonempty := by
    rw [points]; simp [Finset.Nonempty]
  have part := row_partition W H ys s nodup sub
  rw [no_covers_of_empty_inter hb emp,card_empty,Nat.add_zero] at part
  have eq := sum_congr (s₁ := (univ : Finset (Fin ys.length))) rfl (fun i _ =>
    cell_account (rowGround W ys i) (away H ys[i.val]) (E i) s k (mem i) (cap i))
  simp only [Nat.add_assoc, sum_add_distrib, rowGround_card nodup sub (Fin.isLt _)] at eq
  have split := box_split W.card (s+1) ys.length (k-ys.length) [k]
  rw [Nat.add_sub_of_le bound,box_succ W.card s ys.length,← Fin.sum_univ_eq_sum_range] at split
  simp only [rowLoss,sum_add_distrib]
  omega

theorem three_losses (V : Finset α) (M : Family α) (xs : List α) (s k : ℕ)
    (len : xs.length=k) (nd : xs.Nodup) (sub : xs.toFinset ⊆ V) (edge : xs.toFinset ∈ M)
    (rank : ∀ A ∈ M,A.card≤k) (ys : Fin xs.length → List α)
    (B : Fin xs.length → Finset α) (E : ∀ j, Fin (ys j).length → Finset α)
    (nb : ∀ j, (ys j).Nodup) (hb : ∀ j, B j ∈ away M xs[j.val])
    (points : ∀ j, (ys j).toFinset=B j ∩ rowGround V xs j)
    (mem : ∀ j i, E j i ∈ away (away M xs[j.val]) (ys j)[i.val]) :
    (coversOf V (s+2) M).card +
      (∑ j : Fin xs.length, rowLoss (rowGround V xs j) (away M xs[j.val]) (ys j) (E j) s k) =
        boxCount V.card (s+2) [k,k,k] := by
  have part := row_partition V M xs (s+1) nd sub
  have emp : ¬ (xs.toFinset ∩ (V \ xs.toFinset)).Nonempty := by simp
  rw [no_covers_of_empty_inter edge emp,card_empty,Nat.add_zero] at part
  have bound (j) : (ys j).length≤k := by
    rw [← List.toFinset_card_of_nodup (nb j),points j]
    exact (card_le_card inter_subset_left).trans (rank _ (mem_away.mp (hb j)).1)
  have eq := sum_congr (s₁ := (univ : Finset (Fin xs.length))) rfl (fun j _ =>
    row_account (rowGround V xs j) (away M xs[j.val]) (ys j) (E j) s k (nb j) (bound j)
      (B j) (hb j) (points j) (mem j) (fun i => rank _ (mem_away.mp (mem_away.mp (mem j i)).1).1))
  simp only [sum_add_distrib,rowGround_card nd sub (Fin.isLt _)] at eq
  rw [part,Nat.add_zero,eq,box_succ V.card (s+1) k]
  conv_rhs => rw [← len, ← Fin.sum_univ_eq_sum_range]
  congr 1
  simp [len]

end Tau4Covering
