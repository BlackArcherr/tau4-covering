module

public import Tau4Covering.Main
public import Tau4Covering.BoxPolynomial
public import Tau4Covering.SecondMaximum
public import Tau4Covering.SharpLinearMargin
public import Tau4Covering.WindowTheorem

/-! # The cardinality formula and the two stability scales in the paper -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

theorem three_equal_blocks {v r m : ℕ} (h : 3*m ≤ v) :
    boxCount v r [m,m,m] + 3*(v-m).choose r + (v-3*m).choose r =
      v.choose r + 3*(v-2*m).choose r := by
  have a := box_exclusion v r m [m,m] (by simp; omega)
  have b := box_exclusion v r m [m] (by simp; omega)
  have c := box_exclusion (v-m) r m [m] (by simp; omega)
  have d := box_exclusion v r m [] (by simp; omega)
  have e := box_exclusion (v-m) r m [] (by simp; omega)
  have f := box_exclusion (v-m-m) r m [] (by simp; omega)
  simp only [box_nil] at d e f
  rw [show v-2*m=v-m-m by omega, show v-3*m=v-m-m-m by omega]
  omega

/-- Inclusion-exclusion, in additive form so that there is no truncation. -/
theorem Config.closed_size {n k : ℕ} (c : Config (Fin n) k) (hk : 3≤k) (hn : 3*k-2≤n) :
    let N := n-1
    let m := k-1
    c.family.card + 3*(N-m).choose m + (N-3*m).choose m =
      N.choose m + 3*(N-2*m).choose m + 3*referenceTail (N-k) k + 6 := by
  have h := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) hk
    (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
    (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  rw [show n-1-2*k=n-1-k-k by omega] at h
  have b := three_equal_blocks (v := n-1) (r := k-1) (m := k-1) (by omega)
  dsimp only [referenceTail]
  rw [Config.family,card_star _ _ _ _ (fun _ => c.outside_core),c.card_core,h]
  omega

theorem linear_second_maximum {n k : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k)
    (c : Config (Fin n) k) :
    let U := (n-1-k).choose (k-1)
    let T := referenceTail (n-1-k) k
    ∃ F : Family (Fin n), OffReference c F ∧ (∀ G, OffReference c G → G.card≤F.card) ∧
      7*U ≤ 10000*(c.family.card-F.card) ∧ c.family.card-F.card < T ∧ 2*T ≤ U := by
  obtain ⟨E,sz,int,cov,off,_,less⟩ := stability_example (by omega : 8≤k) lo c
  let S := (univ : Finset (Family (Fin n))).filter (OffReference c)
  have ex : E ∈ S := mem_filter.mpr ⟨mem_univ _,sz,int,cov,off⟩
  obtain ⟨F,hF,m⟩ := exists_max_image S Finset.card ⟨E,ex⟩
  have q : OffReference c F := (mem_filter.mp hF).2
  have ge := m E ex
  have gap := linear_stability_700 hk lo hi c F q.1 q.2.1 q.2.2.1 q.2.2.2
  have bound := twice_tail_le_layer (k := k) (v := n-1-k) (by omega) (by omega)
  dsimp only
  exact ⟨F,q,fun G h => m G (mem_filter.mpr ⟨mem_univ _,h⟩),by omega,by omega,bound⟩

/-- The explicit lower-window threshold is strictly positive in both branches. -/
theorem window_margin_positive {k s : ℕ} (hk : 10*s+13≤k) : ¬ WindowMargin k s 0 := by
  unfold WindowMargin
  split
  · omega
  · obtain ⟨_,h₁,h₂⟩ := window_layers hk (by omega)
    simp only [Nat.zero_add]
    omega

end Tau4Covering
