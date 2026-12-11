module

public import Tau4Covering.StarCentre
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The 2-(6,3,2) design and inequivalent extremizers (Example В.4) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- The ten columns, in the order 124,135,146,236,256,345,123,156,245,346. -/
private def designRows : Fin 6 → Finset (Fin 10)
  | 0 => {0,1,2,6,7}
  | 1 => {0,3,4,6,8}
  | 2 => {1,3,5,6,9}
  | 3 => {0,2,5,8,9}
  | 4 => {1,4,5,7,8}
  | 5 => {2,3,4,7,9}

private def designWeights (b a : ℕ) (j : Fin 10) := if j.val<6 then b else a

/-- Two possible pair-intersection sizes, with a pair attaining the first. -/
def PairSizes {α : Type*} [DecidableEq α] (M : Family α) (a b : ℕ) : Prop :=
  (∃ A ∈ M, ∃ B ∈ M, A ≠ B ∧ (A ∩ B).card=a) ∧
  ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card=a ∨ (A ∩ B).card=b

theorem window_design {β : Type*} [DecidableEq β] (V : Finset β) {k a b : ℕ}
    (room : 2*k ≤ V.card) (repr : 3*b+2*a=k) (pos : 0 < b) :
    ∃ G : Family β, G.card=6 ∧ (∀ A ∈ G, A ⊆ V) ∧ (G : Set (Finset β)).Sized k ∧
      (G : Set (Finset β)).Intersecting ∧ CoverAtLeast G 3 ∧ (∃ D, D.card=3 ∧ Covers G D) ∧
      PairSizes G (2*b) (a+b) := by
  let w := designWeights b a
  have total : (∑ z, w z) ≤ V.card := by norm_num [Fin.sum_univ_succ,w,designWeights]; omega
  have sep : ∀ i j : Fin 6, i ≠ j → ∃ z ∈ designRows i, z ∉ designRows j ∧ z.val<6 := by decide
  have meet : ∀ i j : Fin 6, ∃ z ∈ designRows i ∩ designRows j, z.val<6 := by decide
  have miss : ∀ z z' : Fin 10, ∃ i, z ∉ designRows i ∧ z' ∉ designRows i := by decide
  have positive (z : Fin 10) (h : z.val < 6) : 0 < w z := by simpa [w,designWeights,h] using pos
  obtain ⟨E,inj,sub,count,wit,hi,ht⟩ := realize_incidence (by decide : 0 < 6) w designRows V total
    (by intro i j h; obtain ⟨z,ha,hb,hz⟩ := sep i j h; exact ⟨z,ha,hb,positive z hz⟩)
    (by intro i j; obtain ⟨z,h,hz⟩ := meet i j; exact ⟨z,h,positive z hz⟩) miss
  let G := univ.image E
  have mem (i : Fin 6) : E i ∈ G := mem_image_of_mem E (mem_univ i)
  have size (i : Fin 6) : (E i).card=k := by
    have hc := count i i
    rw [inter_self,inter_self] at hc; rw [hc]
    fin_cases i <;> norm_num [designRows,w,designWeights,Finset.sum_insert] <;> omega
  obtain ⟨x,_,hx⟩ := wit 0 (positive _ (by decide))
  obtain ⟨y,_,hy⟩ := wit 1 (positive _ (by decide))
  obtain ⟨z,_,hz⟩ := wit 3 (positive _ (by decide))
  have cov : Covers G {x,y,z} := by
    intro D hD; obtain ⟨i,_,rfl⟩ := mem_image.mp hD
    have all : ∀ i, 0 ∈ designRows i ∨ 1 ∈ designRows i ∨ 3 ∈ designRows i := by decide
    rcases all i with h|h|h
    · exact ⟨x,by simp,(hx i).mpr h⟩
    · exact ⟨y,by simp,(hy i).mpr h⟩
    · exact ⟨z,by simp,(hz i).mpr h⟩
  have spectra : ∀ i j : Fin 6, i≠j →
      (∑ z ∈ designRows i ∩ designRows j, w z)=2*b ∨ (∑ z ∈ designRows i ∩ designRows j, w z)=a+b := by
    have cases : ∀ i j : Fin 6, i ≠ j →
        ∃ u v : Fin 10, u ≠ v ∧ (u.val < 6 ∧ v.val < 6 ∨ u.val < 6 ∧ 6 ≤ v.val) ∧
          designRows i ∩ designRows j={u,v} := by decide
    intro i j h
    obtain ⟨u,v,ne,kind,e⟩ := cases i j h
    rw [e,sum_insert (by simpa using ne : u ∉ ({v} : Finset _)),sum_singleton]
    rcases kind with ⟨hu,hv⟩|⟨hu,hv⟩
    · left; simp [w,designWeights,hu,hv]; omega
    · right; simp [w,designWeights,hu,Nat.not_lt.mpr hv,Nat.add_comm]
  refine ⟨G,by simp [G,card_image_of_injective _ inj],?_,?_,hi,ht,
    ⟨_,(show ({x,y,z} : Finset β).card ≤ 3 from card_le_three).antisymm (ht _ cov),cov⟩,?_,?_⟩
  · intro D hD; obtain ⟨i,_,rfl⟩ := mem_image.mp hD; exact sub i
  · intro D hD; obtain ⟨i,_,rfl⟩ := mem_image.mp hD; exact size i
  · refine ⟨E 0,mem _,E 3,mem _,inj.ne (by decide),?_⟩
    rw [count,show designRows 0 ∩ designRows 3=({0,2} : Finset (Fin 10)) by decide]
    norm_num [w,designWeights,Finset.sum_insert]; omega
  · intro A hA B hB ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hB
    rw [count]; exact spectra i j (fun h => ne (h ▸ rfl))

private theorem sizes_of_copy {n a b c d : ℕ} {F G : Family (Fin n)} (h : IsCopy F G)
    (hF : PairSizes F a b) (hG : PairSizes G c d) : a=c ∨ a=d := by
  obtain ⟨σ,rfl⟩ := h
  obtain ⟨A,hA,B,hB,ne,card⟩ := hF.1
  obtain ⟨P,hP,rfl⟩ := mem_image.mp hA
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hB
  have h := hG.2 P hP Q hQ (fun h => ne (h ▸ rfl))
  rw [← map_inter,card_map] at card
  rwa [← card]

/-- At least floor(k/6) pairwise nonisomorphic maximizers of Theorem В. -/
theorem window_many_maximizers {n k s : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s) :
    ∃ F : Fin (k/6) → Family (Fin n), (∀ i, SixCompletion k (F i)) ∧
      ∀ i j, i ≠ j → ¬ IsCopy (F i) (F j) := by
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  let b (i : Fin (k/6)) := 2*i.val+2-k%2
  let a (i : Fin (k/6)) := (k-3*b i)/2
  have repr (i : Fin (k/6)) : 3*b i+2*a i=k := by dsimp [a,b]; omega
  have positive (i : Fin (k/6)) : 0<b i := by dsimp [b]; omega
  have room : 2*k ≤ V.card := by simp [V,card_erase_of_mem]; omega
  choose G six sub size inter cov _cover spec using
    (fun i : Fin (k/6) => window_design V room (repr i) (positive i))
  let F (i : Fin (k/6)) := star univ x (k-1) (G i)
  have avoid (i) : away (F i) x=G i := away_star _ _ _ _ (fun A h => (subset_erase.mp (sub i A h)).2)
  refine ⟨F,fun i => ⟨x,G i,six i,sub i,size i,inter i,cov i,rfl⟩,?_⟩
  intro i j ne h
  obtain ⟨σ,hσ⟩ := h
  change F i = relabel σ (F j) at hσ
  have hc : σ x=x := by
    by_contra hn'
    have gt := unique_window_centre hk hn x (G i) (six i) (sub i) (size i) (inter i) (cov i) (σ x) hn'
    change 6 < (away (F i) (σ x)).card at gt
    rw [hσ,away_relabel,card_relabel,avoid,six] at gt
    omega
  have cores : G i = relabel σ (G j) := by
    have e := away_relabel σ (F j) x
    rw [← hσ,hc,avoid,avoid] at e; exact e
  have reverse : G j = relabel σ.symm (G i) := by
    rw [cores]; unfold relabel; rw [image_image]
    have cancel (D : Finset (Fin n)) : (D.map σ.toEmbedding).map σ.symm.toEmbedding=D :=
      (Equiv.finsetCongr σ).symm_apply_apply D
    ext D; simp [Function.comp_def,cancel]
  have h₁ := sizes_of_copy (show IsCopy (G i) (G j) from ⟨σ,cores⟩) (spec i) (spec j)
  have h₂ := sizes_of_copy (show IsCopy (G j) (G i) from ⟨σ.symm,reverse⟩) (spec j) (spec i)
  have e : b i=b j := by have := repr i; have := repr j; omega
  exact ne (Fin.ext (by dsimp [b] at e; omega))

end Tau4Covering
