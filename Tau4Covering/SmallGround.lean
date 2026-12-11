module

public import Tau4Covering.Star
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-! # The elementary cases n≤2k at the beginning of Appendix В -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

theorem small_ground_empty {n k : ℕ} (hk : 4 ≤ k) (hn : n ≤ k+2) (F : Family (Fin n))
    (sz : (F : Set (Finset (Fin n))).Sized k) : ¬ CoverAtLeast F 4 := by
  let V := (univ : Finset (Fin n))
  have v : V.card=n := by simp [V]
  obtain ⟨D,hD,dc⟩ := exists_subset_card_eq (s := V) (n := min n 3) (by omega)
  have room : (V \ D).card<k := by rw [card_sdiff_of_subset hD,dc,v]; omega
  have cov : Covers F D := by
    intro A ha; by_contra! h
    have incl : A ⊆ V \ D := fun x hx => mem_sdiff.mpr ⟨mem_univ _,fun hd => h x hd hx⟩
    have c := card_le_card incl; rw [sz ha] at c; omega
  intro ht; have := ht _ cov; omega

theorem small_ground_full {n k : ℕ} (lo : k+3 ≤ n) (hi : n<2*k) :
    let F := (univ : Finset (Fin n)).powersetCard k
    (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4 ∧
    F.card=n.choose k ∧ ∀ G : Family (Fin n), (G : Set (Finset (Fin n))).Sized k →
      G ⊆ F ∧ (G.card=F.card ↔ G=F) := by
  let V := (univ : Finset (Fin n))
  let F := V.powersetCard k
  have v : V.card=n := by simp [V]
  refine ⟨fun _ h => (mem_powersetCard.mp h).2,?_,?_,by rw [card_powersetCard,card_univ,Fintype.card_fin],?_⟩
  · intro A hA B hB dis
    have c := card_le_card (subset_univ (A ∪ B))
    rw [card_union_of_disjoint dis,(mem_powersetCard.mp hA).2,(mem_powersetCard.mp hB).2,card_univ,Fintype.card_fin] at c
    omega
  · intro D cov; by_contra! sm
    obtain ⟨A,hA,hc⟩ := exists_subset_card_eq (s := V \ D) (n := k)
      (by rw [card_sdiff_of_subset (subset_univ _),v]; omega)
    obtain ⟨z,hz,hzA⟩ := cov A (mem_powersetCard.mpr ⟨subset_univ _,hc⟩)
    exact (mem_sdiff.mp (hA hzA)).2 hz
  · intro G sz
    have sub : G ⊆ F := fun A h => mem_powersetCard.mpr ⟨subset_univ _,sz h⟩
    exact ⟨sub,fun h => eq_of_subset_of_card_le sub h.ge,fun h => congrArg card h⟩

/-- At n=2k the majority on seven points attains the complement-pair bound. -/
theorem half_ground_maximum {n k : ℕ} (hk : 4 ≤ k) (hn : n=2*k) :
    ∃ (S : Finset (Fin n)) (F : Family (Fin n)), S.card=7 ∧
      (∀ A, A ∈ F ↔ A.card=k ∧ 4 ≤ (A ∩ S).card) ∧
      (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F 4 ∧
      F.card=(n-1).choose (k-1) ∧ ∀ G : Family (Fin n), (G : Set (Finset (Fin n))).Sized k →
        (G : Set (Finset (Fin n))).Intersecting → G.card ≤ F.card := by
  let V := (univ : Finset (Fin n))
  have v : V.card=n := by simp [V]
  obtain ⟨S,_,seven⟩ := exists_subset_card_eq (s := V) (n := 7) (by omega)
  let F := (V.powersetCard k).filter (fun A => 4≤(A ∩ S).card)
  let G := (V.powersetCard k).filter (fun A => ¬4≤(A ∩ S).card)
  have mem (A) : A ∈ F ↔ A.card=k ∧ 4≤(A ∩ S).card := by simp [F,V]
  have comp (A : Finset (Fin n)) : ((V \ A) ∩ S).card + (A ∩ S).card=7 := by
    have eq : (V \ A) ∩ S=S \ (A ∩ S) := by ext x; simp [V]; tauto
    rw [eq,card_sdiff_add_card_eq_card inter_subset_right,seven]
  have reflect : G.image (V \ ·)=F := by
    ext A; constructor
    · intro h; obtain ⟨P,hP,rfl⟩ := mem_image.mp h
      obtain ⟨hv,sm⟩ := mem_filter.mp hP
      rw [mem,card_sdiff_of_subset (subset_univ _),v,(mem_powersetCard.mp hv).2]
      have := comp P; omega
    · intro h
      obtain ⟨hc,maj⟩ := (mem A).mp h
      refine mem_image.mpr ⟨V \ A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,
        Finset.sdiff_sdiff_eq_self (subset_univ A)⟩
      · rw [card_sdiff_of_subset (subset_univ _),v,hc]; omega
      · have := comp A; omega
  have inj : Function.Injective (V \ ·) := by
    intro A B h
    have hh := congrArg (fun D => V \ D) h
    change V \ (V \ A) = V \ (V \ B) at hh
    rwa [Finset.sdiff_sdiff_eq_self (show A ⊆ V from subset_univ _),Finset.sdiff_sdiff_eq_self (show B ⊆ V from subset_univ _)] at hh
  have eqsize : G.card=F.card := by rw [← reflect,card_image_of_injective _ inj]
  have total := card_filter_add_card_filter_not (s := V.powersetCard k) (fun A => 4≤(A ∩ S).card)
  change F.card+G.card=_ at total
  rw [card_powersetCard,v] at total
  have p := Nat.choose_succ_succ' (n-1) (k-1)
  rw [show n-1+1=n by omega,show k-1+1=k by omega] at p
  have e := Nat.choose_symm_of_eq_add (n := n-1) (a := k) (b := k-1) (by omega)
  have maximal : F.card=(n-1).choose (k-1) := by omega
  refine ⟨S,F,seven,mem,fun A h => ((mem A).mp h).1,?_,?_,maximal,?_⟩
  · intro A hA B hB dis
    have h := card_le_card (union_subset (inter_subset_right (s₁ := A)) (inter_subset_right (s₁ := B)) : A ∩ S ∪ (B ∩ S) ⊆ S)
    rw [card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left),seven] at h
    have := ((mem A).mp hA).2; have := ((mem B).mp hB).2; omega
  · intro D cov; by_contra! sm
    have rem := le_card_sdiff D S
    obtain ⟨C,cS,c₄⟩ := exists_subset_card_eq (s := S \ D) (n := 4) (by omega)
    have inc : C ⊆ V \ D := cS.trans (sdiff_subset_sdiff_left D (subset_univ S))
    obtain ⟨A,cA,aV,ac⟩ := exists_subsuperset_card_eq inc (by omega : C.card ≤ k)
      (by rw [card_sdiff_of_subset (subset_univ _),v]; omega)
    have count := card_le_card (subset_inter cA (cS.trans sdiff_subset))
    obtain ⟨z,hz,hzA⟩ := cov A ((mem A).mpr ⟨ac,by omega⟩)
    exact (mem_sdiff.mp (aV hzA)).2 hz
  · intro H sz inter; rw [maximal]; exact erdos_ko_rado inter sz (by omega)

end Tau4Covering
