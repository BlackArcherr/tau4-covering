module

public import Tau4Covering.Shadow

/-! # A two-case shadow bound for a punctured core -/

@[expose] public section

namespace Tau4Covering

open Finset
open Finset.Colex
open scoped Classical FinsetFamily

private def groundPrefix (n a : ℕ) : Finset (Fin n) :=
  (range (min a n)).attachFin (by intro i hi; exact (mem_range.mp hi).trans_le (min_le_right ..))

@[simp] private theorem mem_prefix {n a : ℕ} (i : Fin n) : i ∈ groundPrefix n a ↔ i.val < a := by
  simp [groundPrefix, lt_min_iff, i.isLt]

private theorem prefix_card {n a : ℕ} (ha : a ≤ n) : (groundPrefix n a).card = a := by
  simp [groundPrefix, min_eq_left ha]

private theorem prefix_init {n a : ℕ} (d : ℕ) :
    IsInitSeg ((groundPrefix n a).powersetCard d) d := by
  refine ⟨Set.sized_powersetCard _ _, ?_⟩
  intro A B hA hB
  refine mem_powersetCard.mpr ⟨?_,hB.2⟩
  intro i hi
  by_cases ha : a < n
  · have htop : ∀ j ∈ A, j < (⟨a,ha⟩ : Fin n) := fun j hj => mem_prefix j |>.mp ((mem_powersetCard.mp hA).1 hj)
    exact (mem_prefix i).mpr (forall_lt_mono hB.1.le htop i hi)
  · exact (mem_prefix i).mpr (by have := i.isLt; omega)

private theorem initial_subset {n d : ℕ} {S T : Family (Fin n)} (hs : IsInitSeg S d)
    (ht : IsInitSeg T d) (hc : S.card ≤ T.card) : S ⊆ T := by
  obtain h | h := hs.total ht
  · exact h
  · exact (eq_of_subset_of_card_le h hc).symm.subset

/-- Two alternatives for the shadow of a uniform family. This combines
Kruskal–Katona with integral local density bounds on successive point layers. -/
theorem colex_shadow_cases {n d r a : ℕ} (hr : 0 < r) (hrd : r ≤ d) (hda : d ≤ a)
    (ha : a < d+r) (hn : d+r ≤ n) (F : Family (Fin n))
    (hs : (F : Set (Finset (Fin n))).Sized d) (hlo : a.choose d ≤ F.card)
    (hhi : F.card ≤ (d+r).choose d) :
    a.choose r + F.card ≤ (lowerLayer r F).card + a.choose d ∨
      r*F.card + (d-r)*(d+r).choose d ≤ d*(lowerLayer r F).card := by
  obtain ⟨C,hcard,hC⟩ := exists_colex_size (hhi.trans (Nat.choose_le_choose _ hn))
  have hdown := colex_minimizes_layer hrd hs hcard.le hC
  let V := groundPrefix n (d+r)
  let W := groundPrefix n (d+r-1)
  let S := groundPrefix n a
  have hcV : V.card = d+r := prefix_card hn
  have hcW : W.card = d+r-1 := prefix_card (by omega)
  have hcS : S.card = a := prefix_card (by omega)
  have hSV : S ⊆ W := by
    intro i hi
    have hh := (mem_prefix i).mp hi
    exact (mem_prefix i).mpr (by omega)
  have hSC : S.powersetCard d ⊆ C := initial_subset (prefix_init d) hC (by simpa [hcS,hcard] using hlo)
  have hCV : C ⊆ V.powersetCard d := initial_subset hC (prefix_init d) (by simpa [hcV,hcard] using hhi)
  obtain h | h := hC.total (prefix_init (a := d+r-1) d)
  · left
    have h' := shadow_surplus hr hrd S W C hSV (by omega) (by omega) hSC h
    rw [hcS,hcard] at h'; omega
  · right
    let x : Fin n := ⟨d+r-1, by omega⟩
    have hx : x ∈ V := (mem_prefix x).mpr (by dsimp [x]; omega)
    have he : V.erase x = W := by
      ext z
      simp only [V,W,mem_erase,mem_prefix,Ne,Fin.ext_iff,x]; omega
    have h' := top_shadow_bound hr hrd V x hx hcV C (he ▸ h) hCV
    rw [hcV,hcard] at h'
    exact h'.trans (Nat.mul_le_mul_left _ hdown)

/-- An initial segment of size at most (d+r choose d) has at least as
many r-subsets as d-sets. This form permits the original family to live
on a larger labelled ground. -/
theorem small_shadow_growth {n d r : ℕ} (hr : r ≤ d) (room : d+r ≤ n)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized d) (cap : F.card ≤ (d+r).choose d) :
    F.card ≤ (lowerLayer r F).card := by
  obtain ⟨C,c,init⟩ := exists_colex_size (cap.trans (Nat.choose_le_choose _ room))
  have vv := prefix_card (n := n) room
  have sub : C ⊆ (groundPrefix n (d+r)).powersetCard d := initial_subset init (prefix_init d)
    (by rw [card_powersetCard,vv,c]; exact cap)
  have bound := density_growth _ _ hr vv.le sub
  rw [← c]
  exact bound.trans (colex_minimizes_layer hr sz c.le init)

/-- Cross-intersection surplus for a colex segment including a partial
second layer. This is the integral shadow estimate needed for Theorem A′. -/
theorem two_layer_surplus {n d r a : ℕ} (hr : 2 ≤ r) (rd : r ≤ d) (da : d ≤ a)
    (capA : a ≤ d+r-2) (room : d+r ≤ n) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized d)
    (low : a.choose d ≤ F.card) (cap : F.card ≤ (d+r-1).choose d + (d+r-2).choose (d-1)) :
    a.choose r+F.card ≤ (lowerLayer r F).card+a.choose d := by
  let V := groundPrefix n (d+r)
  let W := groundPrefix n (d+r-1)
  let S := groundPrefix n a
  have v : V.card=d+r := prefix_card room
  have w : W.card=d+r-1 := prefix_card (by omega)
  have s : S.card=a := prefix_card (by omega)
  have max : F.card ≤ (d+r).choose d := by
    have pas := Nat.choose_succ_succ' (d+r-1) (d-1)
    rw [show d+r-1+1=d+r by omega,show d-1+1=d by omega] at pas
    have mono := Nat.choose_le_choose (d-1) (show d+r-2 ≤ d+r-1 by omega)
    omega
  obtain ⟨C,cc,init⟩ := exists_colex_size (max.trans (Nat.choose_le_choose _ room))
  have down := colex_minimizes_layer rd sz cc.le init
  have SC : S.powersetCard d ⊆ C := initial_subset (prefix_init d) init (by rw [card_powersetCard,s,cc]; exact low)
  have CV : C ⊆ V.powersetCard d := initial_subset init (prefix_init d) (by rw [card_powersetCard,v,cc]; exact max)
  have SW : S ⊆ W := fun i h => (mem_prefix i).mpr (by have := (mem_prefix i).mp h; omega)
  rcases init.total (prefix_init (n := n) (a := d+r-1) d) with inside | full
  · have h := shadow_surplus (by omega : 0<r) rd S W C SW (by omega) (by omega) SC inside
    rw [s,cc] at h; omega
  let x : Fin n := ⟨d+r-1,by omega⟩
  have xV : x ∈ V := (mem_prefix x).mpr (by dsimp [x]; omega)
  have ew : V.erase x=W := by ext z; simp only [V,W,mem_erase,mem_prefix,Ne,Fin.ext_iff,x]; omega
  obtain ⟨out,linkSub⟩ := split_support (x := x) CV
  rw [ew] at out linkSub
  have awayEq : away C x=W.powersetCard d := Finset.Subset.antisymm out (by
    intro E hE
    refine mem_away.mpr ⟨full hE,?_⟩
    intro hx; have hxW := (mem_powersetCard.mp hE).1 hx
    have := (mem_prefix x).mp hxW; dsimp [x] at this; omega)
  have pieces := card_away_add_link C x
  rw [awayEq,card_powersetCard,w,cc] at pieces
  have sup := small_shadow_growth (n := n) (d := d-1) (r := r-1) (by omega) (by omega)
    (link C x) (fun _ h => (mem_powersetCard.mp (linkSub h)).2) (by rw [show d-1+(r-1)=d+r-2 by omega]; omega)
  have base := shadow_surplus (by omega : 0<r) rd S W (W.powersetCard d) SW (by omega) (by omega)
    (fun E h => mem_powersetCard.mpr ⟨(mem_powersetCard.mp h).1.trans SW,(mem_powersetCard.mp h).2⟩) (fun _ h => h)
  rw [card_powersetCard,s,w] at base
  have split := layer_split (F := C) (x := x) (r-1)
  rw [show r-1+1=r by omega,awayEq] at split
  omega

/-- At a point of maximum degree, double counting and EKR bound the core
strictly below the full one-point colex layer. -/
theorem exists_core_average {n k : ℕ} (hn : 0 < n) (hk : k ≤ n/2)
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) :
    ∃ x : Fin n, n*(away F x).card ≤ (n-k)*(n-1).choose (k-1) := by
  let x₀ : Fin n := ⟨0,hn⟩
  obtain ⟨x, _, hmin⟩ := exists_min_image (univ : Finset (Fin n)) (fun x => (away F x).card)
    ⟨x₀, mem_univ _⟩
  have hc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := F) (t := (univ : Finset (Fin n)))
    (fun (A : Finset (Fin n)) (y : Fin n) => y ∉ A)
  have hleft (A : Finset (Fin n)) (ha : A ∈ F) :
      ((univ : Finset (Fin n)).bipartiteAbove (fun (B : Finset (Fin n)) y => y ∉ B) A).card = n-k := by
    have he : (univ : Finset (Fin n)).bipartiteAbove (fun (B : Finset (Fin n)) y => y ∉ B) A = univ \ A := by
      ext y; simp [bipartiteAbove]
    rw [he,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hs ha]
  rw [sum_const_nat hleft] at hc
  change F.card*(n-k) = ∑ y : Fin n, (away F y).card at hc
  have minsum := sum_le_sum (g := fun y : Fin n => (away F y).card) hmin
  rw [sum_const_nat (fun _ _ => rfl), card_univ, Fintype.card_fin, ← hc, Nat.mul_comm F.card] at minsum
  exact ⟨x,minsum.trans (Nat.mul_le_mul_left _ (erdos_ko_rado hi hs hk))⟩

end Tau4Covering
