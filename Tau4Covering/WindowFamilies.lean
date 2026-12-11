module

public import Tau4Covering.WindowConstruction
public import Tau4Covering.WindowPairs

/-! # Attainment and eventual failure of the lower-window formula -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- A single close pair makes the elementary union bound strict. -/
theorem close_pair_strict (V : Finset α) (F : Family α) {k s : ℕ}
    (hk : 2 ≤ k) (hv : V.card=2*k+s) (sub : ∀ A ∈ F, A ⊆ V) (size : (F : Set (Finset α)).Sized k)
    {A B} (ha : A ∈ F) (hb : B ∈ F) (ne : A ≠ B) (close : distance A B ≤ s+1) :
    (misses V (k-1) F).card < F.card*(k+s).choose (k-1) := by
  let T (E : Finset α) := (V \ E).powersetCard (k-1)
  have cost (E) (h : E ∈ F) : (T E).card=(k+s).choose (k-1) := by
    change ((V \ E).powersetCard (k-1)).card=_
    rw [card_powersetCard,card_sdiff_of_subset (sub E h),hv,size h,show 2*k+s-k=k+s by omega]
  have overlap := avoiding_pair_card (k-1) (sub A ha) (sub B hb)
  change (T A ∩ T B).card = _ at overlap
  rw [size ha,hv,show 2*k+s-k=k+s by omega] at overlap
  obtain ⟨D,hD⟩ := card_pos.mp (overlap ▸ Nat.choose_pos (by change k-1 ≤ k+s-distance A B; omega))
  let R := F.erase A
  have rest : (R.biUnion T).card ≤ R.card*(k+s).choose (k-1) :=
    card_biUnion_le.trans_eq (sum_const_nat (fun E h => cost E (mem_erase.mp h).2))
  have hr : F.card=R.card+1 := (card_erase_add_one ha).symm
  have he : F.biUnion T=T A ∪ R.biUnion T := by conv_lhs => rw [← insert_erase ha,biUnion_insert]
  have pair : D ∈ T A ∩ R.biUnion T := mem_inter.mpr ⟨(mem_inter.mp hD).1,
    mem_biUnion.mpr ⟨B,mem_erase.mpr ⟨ne.symm,hb⟩,(mem_inter.mp hD).2⟩⟩
  have hpos := card_pos.mpr ⟨D,pair⟩
  have loss := card_union_add_card_inter (T A) (R.biUnion T)
  rw [cost A ha] at loss
  rw [misses_eq_biUnion]
  change (F.biUnion T).card < F.card*(k+s).choose (k-1)
  rw [he,hr,Nat.add_mul,Nat.one_mul]; omega

/-- Admissibility and exact size accounting for any six-edge core. -/
theorem six_star (x : Fin n) (G : Family (Fin n)) {k : ℕ} (hk : 7 ≤ k) (hn : k+3 ≤ n)
    (six : G.card=6) (sub : ∀ A ∈ G, A ⊆ univ.erase x) (size : (G : Set (Finset (Fin n))).Sized k)
    (hi : (G : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast G 3) :
    let F := star univ x (k-1) G
    (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4 ∧
      F.card+(misses (univ.erase x) (k-1) G).card=(n-1).choose (k-1)+6 := by
  dsimp only
  have sz := sized_star (x := x) (V := univ) (r := k-1) (G := G) (by rwa [show k-1+1=k by omega])
  rw [show k-1+1=k by omega] at sz
  refine ⟨sz,intersecting_star hi,coverAtLeast_star sub (fun A h => by rw [size h]; omega) (by omega)
    (by simpa only [card_univ,Fintype.card_fin] using (show k-1+3+1 ≤ n by omega)) ht,?_⟩
  have h := covers_add_misses (univ.erase x) (k-1) G
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
  rw [card_star _ _ _ _ (fun A h => (subset_erase.mp (sub A h)).2),six]; omega

/-- The expected lower-window value is attained throughout the range of
Theorem В, even up to k ≥ 7s+4 when a six-edge core fits. -/
theorem window_attainment {k s n : ℕ} (hk : 13 ≤ k) (hs : 7*s+4 ≤ k) (hn : n=2*k+1+s) :
    ∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧
      (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4 ∧
      F.card+6*(k+s).choose (k-1)=(n-1).choose (k-1)+6 := by
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  have hv : V.card=2*k+s := by simp [V,card_erase_of_mem]; omega
  obtain ⟨G,_,_,six,sub,size,hi,ht,_⟩ := sharp_six_construction (k := k) (s := 0) V (by omega) (by omega) (by omega)
  have loss := six_misses_exact V G hv.le hs sub size hi ht six
  rw [hv,show 2*k+s-k=k+s by omega] at loss
  obtain ⟨sz,inter,cov,h⟩ := six_star x G (by omega) (by omega) six sub size hi ht
  exact ⟨_,sz,inter,cov,by change _+(misses V (k-1) G).card=_ at h; rwa [loss] at h⟩

/-- Corollary В.7. From the stated endpoint onward an explicit family has
strictly more members than the six-layer formula. The additive form preserves
the claim even when the signed expression on the right becomes negative. -/
theorem window_failure {k n : ℕ} (hk : 13 ≤ k) (hn : 2*k+1+(k-3+6)/7 ≤ n) :
    ∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧
      (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4 ∧
      (n-1).choose (k-1)+6 < F.card+6*(n-1-k).choose (k-1) := by
  let s := (k-3+6)/7
  let t := n-(2*k+1)
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  have hv : V.card=2*k+t := by simp [V,card_erase_of_mem,t]; omega
  have st : s ≤ t := by dsimp [s,t]; omega
  have hr : 4*s+3 ≤ k := by dsimp [s]; omega
  obtain ⟨G,A,B,six,sub,size,hi,ht,_,ha,hb,ne,dist⟩ :=
    sharp_six_construction V (by omega : 2*k+s ≤ V.card) hr (by dsimp [s]; omega)
  have l := close_pair_strict V G (by omega) hv sub size ha hb ne (by rw [dist]; dsimp [s] at *; omega)
  obtain ⟨sz,int,cov,count⟩ := six_star x G (by omega) (by omega) six sub size hi ht
  rw [six] at l
  change _+(misses V (k-1) G).card=_ at count
  exact ⟨_,sz,int,cov,by rw [show n-1-k=k+t by dsimp [t]; omega]; omega⟩

end Tau4Covering
