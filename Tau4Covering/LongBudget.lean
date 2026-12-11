module

public import Tau4Covering.LongCounts
public import Tau4Covering.SmallCore
public import Tau4Covering.Rigidity

/-! # The slack budget of a competitive family in the unbounded range -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

/-- Adding one point to a block contributes only the transversals through that point. -/
theorem box_add_point (v r a : ℕ) (ms : List ℕ) :
    boxCount v (r+1) ((a+1)::ms) = boxCount v (r+1) (a::ms) + boxCount (v-a-1) r ms := by
  rw [box_split v (r+1) a 1,box_one]

theorem box_comm_three (N r a b c : ℕ) :
    boxCount N r [a,b,c] = boxCount N r [c,a,b] := box_perm (List.perm_middle (a := c) (l₁ := [a,b]) (l₂ := [])) _ _

/-- Total cost of adding one point to each of the three (k-1)-blocks. -/
theorem three_block_cost {N k : ℕ} (hk : 3 ≤ k) :
    boxCount N (k-1) [k,k,k] ≤ boxCount N (k-1) [k-1,k-1,k-1]+3*pointLoss (N-k) k := by
  let d := k-1
  let r := k-2
  have grow (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
      boxCount N d [k,a,b] ≤ boxCount N d [d,a,b]+pointLoss (N-k) k := by
    have hh := box_add_point N r d [a,b]
    rw [show r+1=d by dsimp [r,d]; omega, show d+1=k by dsimp [d]; omega,
      show N-d-1=N-k by dsimp [d]; omega] at hh
    have mono := box_mono_blocks (N-k) r (List.Forall₂.cons ha (.cons hb .nil))
    change _ ≤ boxCount N d [d,a,b]+boxCount (N-k) r [k,k]
    omega
  have h₁ := grow k k le_rfl le_rfl
  have h₂ := grow d k (Nat.sub_le ..) le_rfl
  have h₃ := grow d d (Nat.sub_le ..) (Nat.sub_le ..)
  have he := box_perm (List.Perm.swap d k [k]) d N
  have he' := box_comm_three N d d d k
  change boxCount N d [k,k,k] ≤ boxCount N d [d,d,d]+3*pointLoss (N-k) k
  omega

/-- Both the extra-edge cutoff and the surplus from the three reference tails
exceed the small-core budget. -/
theorem long_budget_margins {k v g : ℕ} (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v)
    (hg : 10*g ≤ v.choose (k-4)) :
    g < (v-3).choose (k-4)+6 ∧ g+2*(v-1).choose (k-4) < referenceTail v k+6 := by
  have h₁ := choose_keep_half (a := v) (h := 3) (r := k-4) (by omega) (by omega) (by omega) (by omega)
  have h₂ := choose_keep_half (a := v) (h := 1) (r := k-4) (by omega) (by omega) (by omega) (by omega)
  have ht := reference_tail_floor hk hv
  omega

/-- The first three steps of §9 in cardinal form. The right comparison box
must have slack strictly smaller than 3D₁. -/
theorem long_critical_budget {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4) (hb : c.family.card ≤ F.card) :
    ∃ (x : Fin n) (M : Family (Fin n)), M ⊆ away F x ∧ Critical M 3 ∧
      (M : Set (Finset (Fin n))).Sized k ∧ (M : Set (Finset (Fin n))).Intersecting ∧
      10*(away F x).card ≤ (n-1-k).choose (k-4) ∧
      6 + (coversOf (univ.erase c.center) (k-1) c.core).card ≤
        (away F x).card + (coversOf (univ.erase x) (k-1) M).card ∧
      boxCount (n-1) (k-1) [k,k,k] <
        (coversOf (univ.erase x) (k-1) M).card + 3*pointLoss (n-1-k) k := by
  obtain ⟨x,hsmall⟩ := competitive_small_core hk hn c F hs hi ht hb
  obtain ⟨M,sub,hc,sz,inter,hb⟩ := competitive_critical_core c (by omega) F hs hi ht hb x
  refine ⟨x,M,sub,hc,sz,inter,hsmall,hb,?_⟩
  let v := n-1-k
  have hv : 11*k-1 ≤ v := by dsimp [v]; omega
  have ⟨_,hm⟩ := long_budget_margins hk hv hsmall
  have T := reference_tail_floor hk hv
  have hC := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
    (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
    (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hC
  rw [show n-1-2*k=v-k by dsimp [v]; omega] at hC
  change _ = _ + 3*referenceTail v k at hC
  have hM := three_block_cost (N := n-1) (by omega : 3 ≤ k)
  change boxCount (n-1) (k-1) [k,k,k] < _ + 3*pointLoss v k
  change _ ≤ boxCount (n-1) (k-1) [k-1,k-1,k-1]+3*pointLoss v k at hM
  omega

end Tau4Covering
