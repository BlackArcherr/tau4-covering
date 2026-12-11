module

public import Tau4Covering.ThreeEdgeDeficit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The first two deficits in the sequence compared in Appendices В and Г

At n=2k+1 a maximum family with covering number at least two loses k−1
edges from the full star. For covering number at least three the loss is
3k−4 when k≥7. The witnesses have cores of one and three edges. -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

def HalfAdmissible (n k t : ℕ) (F : Family (Fin n)) :=
  (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast F t

private theorem completion_parts {n k t : ℕ} (x : Fin n) (G : Family (Fin n)) (hk : 1≤k) (ground : n=2*k+1)
    (small : G.card≤k-1) (tcap : t<k) (sub : ∀ A ∈ G,A ⊆ univ.erase x) (rank : (G : Set (Finset (Fin n))).Sized k)
    (inter : (G : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast G t) :
    let F := star univ x (k-1) G
    HalfAdmissible n k (t+1) F ∧ F.card+(misses (univ.erase x) (k-1) G).card=(2*k).choose (k-1)+G.card := by
  dsimp only
  have sz := sized_star (V := univ) (x := x) (r := k-1) (G := G) (by rwa [show k-1+1=k by omega])
  rw [show k-1+1=k by omega] at sz
  have total := covers_add_misses (univ.erase x) (k-1) G
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,ground,Nat.add_sub_cancel] at total
  refine ⟨⟨sz,intersecting_star inter,coverAtLeast_star sub (fun A h => (rank h) ▸ tcap) small (by simp; omega) cov⟩,?_⟩
  rw [card_star _ _ _ _ (fun A h => (subset_erase.mp (sub A h)).2)]; omega

/-- At covering number two the one-edge-core construction attains the upper bound. -/
theorem half_tau_two_maximum {k n : ℕ} (hk : 3≤k) (ground : n=2*k+1) :
    ∃ (x : Fin n) (G F : Family (Fin n)), G.card=1 ∧ F=star univ x (k-1) G ∧ HalfAdmissible n k 2 F ∧
      (∃ D, D.card=2 ∧ Covers F D) ∧ F.card+(k-1)=(2*k).choose (k-1) ∧
      ∀ H, HalfAdmissible n k 2 H → H.card≤F.card := by
  let x : Fin n := ⟨0,by omega⟩; let V := (univ : Finset (Fin n)).erase x
  have v : V.card=2*k := by simp [V,card_erase_of_mem,ground]
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (s := V) (n := k) (by omega)
  let G : Family (Fin n) := {A}
  have rank : (G : Set (Finset (Fin n))).Sized k := by intro B h; obtain rfl := mem_singleton.mp h; exact sz
  obtain ⟨a,ma⟩ := card_pos.mp (by omega : 0<A.card)
  have int : (G : Set (Finset (Fin n))).Intersecting := by
    intro B hB D hD; obtain rfl := mem_singleton.mp hB; obtain rfl := mem_singleton.mp hD
    exact not_disjoint_iff.mpr ⟨a,ma,ma⟩
  have cov : CoverAtLeast G 1 := by
    intro D h; obtain ⟨p,hp,_⟩ := h A (mem_singleton_self _); exact card_pos.mpr ⟨p,hp⟩
  have supp : ∀ E ∈ G,E ⊆ V := by intro E h; exact mem_singleton.mp h ▸ sub
  obtain ⟨ok,count⟩ := completion_parts x G (by omega) ground (by simp [G]; omega) (by omega : 1<k) supp rank int cov
  have loss := half_single_loss (by omega) v sz sub
  change (misses V (k-1) G).card=k at loss
  let F := star univ x (k-1) G
  change F.card+(misses V (k-1) G).card=(2*k).choose (k-1)+G.card at count
  have gc : G.card=1 := card_singleton _
  have saved : F.card+(k-1)=(2*k).choose (k-1) := by omega
  have ne : x≠a := fun eq => (mem_erase.mp (sub ma)).1 eq.symm
  have coverF := covers_star (V := univ) (x := x) (r := k-1) (G := G) (D := {a}) (by simp [G,Covers,ma])
  refine ⟨x,G,F,gc,rfl,ok,⟨{x,a},card_pair ne,coverF⟩,saved,?_⟩
  intro H ad
  have diverse (y : Fin n) : 1≤(away H y).card := by
    by_contra! h
    have e : away H y=∅ := card_eq_zero.mp (by omega)
    have cover : Covers H {y} := by
      intro A hA
      by_cases mem : y ∈ A
      · exact ⟨y,mem_singleton_self _,mem⟩
      · have : A ∈ away H y := mem_away.mpr ⟨hA,mem⟩; simp [e] at this
    have := ad.2.2 {y} cover; simp at this
  have bound := frankl_kupavskii_zakharov (n := n) (k := k) (u := k) (by omega) hk le_rfl H ad.1 ad.2.1
    (by simpa using diverse)
  rw [show n-k-1=k by omega,show n-1=2*k by omega,Nat.choose_symm (show 1≤k by omega),Nat.choose_one_right] at bound
  simp at bound; omega

private theorem three_witness {k n : ℕ} (hk : 7≤k) (ground : n=2*k+1) (x : Fin n) :
    ∃ G : Family (Fin n), G.card=3 ∧ (∀ A ∈ G,A ⊆ univ.erase x) ∧ (G : Set (Finset (Fin n))).Sized k ∧
      (G : Set (Finset (Fin n))).Intersecting ∧ CoverAtLeast G 2 ∧ (∃ D, D.card=2 ∧ x ∉ D ∧ Covers G D) ∧
      (misses (univ.erase x) (k-1) G).card+1=3*k := by
  let V := (univ : Finset (Fin n)).erase x
  have sizeV : V.card=2*k := by simp [V,card_erase_of_mem,ground]
  obtain ⟨C,cV,cs⟩ := exists_subset_card_eq (s := V) (n := k) (by omega)
  obtain ⟨X,xV,xs⟩ := exists_subset_card_eq (s := V \ C) (n := k-1) (by rw [card_sdiff_of_subset cV]; omega)
  have dis : Disjoint X C := disjoint_left.mpr (fun z hz => (mem_sdiff.mp (xV hz)).2)
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (by omega : 1<C.card)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<X.card)
  have na : a ∉ X := fun h => disjoint_left.mp dis h ha
  have nb : b ∉ X := fun h => disjoint_left.mp dis h hb
  let A := insert a X; let B := insert b X; let G : Family (Fin n) := {A,B,C}
  have aV : A ⊆ V := insert_subset (cV ha) (xV.trans sdiff_subset)
  have bV : B ⊆ V := insert_subset (cV hb) (xV.trans sdiff_subset)
  have asz : A.card=k := by change (insert a X).card+0=k; rw [card_insert_of_notMem na,xs]; omega
  have bsz : B.card=k := by change (insert b X).card=k; rw [card_insert_of_notMem nb,xs]; omega
  have sep : A≠B := fun e => (show a ∉ B by simp [B,ab,na]) (e ▸ mem_insert_self ..)
  have zc := disjoint_left.mp dis hz
  have ac : A≠C := fun e => zc (e ▸ mem_insert_of_mem hz)
  have bc : B≠C := fun e => zc (e ▸ mem_insert_of_mem hz)
  have three : G.card=3 := card_triple_eq_three_iff.mpr ⟨sep,ac,bc⟩
  have supp : ∀ E ∈ G,E ⊆ V := by simpa [G] using And.intro aV (And.intro bV cV)
  have rank : (G : Set (Finset (Fin n))).Sized k := by
    intro E h; rcases (show E=A ∨ E=B ∨ E=C by simpa [G] using h) with rfl|rfl|rfl <;> assumption
  have tests (D : Finset (Fin n)) : Covers G D ↔ (∃ i ∈ D,i ∈ A) ∧ (∃ i ∈ D,i ∈ B) ∧ ∃ i ∈ D,i ∈ C := by
    simp [Covers,G]
  have zA : z ∈ A := mem_insert_of_mem hz
  have zB : z ∈ B := mem_insert_of_mem hz
  have aA : a ∈ A := mem_insert_self ..
  have bB : b ∈ B := mem_insert_self ..
  have covers (E) (h : E ∈ G) : Covers G E := by
    rcases (show E=A ∨ E=B ∨ E=C by simpa [G] using h) with e|e|e
    · rw [e]; exact (tests _).2 ⟨⟨a,aA,aA⟩,⟨z,zA,zB⟩,⟨a,aA,ha⟩⟩
    · rw [e]; exact (tests _).2 ⟨⟨z,zB,zA⟩,⟨b,bB,bB⟩,⟨b,bB,hb⟩⟩
    · rw [e]; exact (tests _).2 ⟨⟨a,ha,aA⟩,⟨b,hb,bB⟩,⟨a,ha,ha⟩⟩
  have inter : (G : Set (Finset (Fin n))).Intersecting := fun E h F h' => not_disjoint_iff.mpr (covers E h F h')
  have lower : CoverAtLeast G 2 := by
    intro D cover; by_contra! small
    obtain ⟨p,mem,_⟩ := cover A (by simp [G])
    have pos := card_pos.mpr ⟨p,mem⟩
    obtain ⟨q,eq⟩ := card_eq_one.mp (by omega : D.card=1)
    have h₁ := cover A (by simp [G]); have h₂ := cover B (by simp [G]); have h₃ := cover C (by simp [G])
    simp [eq] at h₁ h₂ h₃
    change q ∈ insert a X at h₁; change q ∈ insert b X at h₂
    rcases mem_insert.mp h₁ with rfl|h
    · exact na ((mem_insert.mp h₂).resolve_left ab)
    · exact disjoint_left.mp dis h h₃
  have za : z≠a := fun e => na (e ▸ hz)
  have cw : Covers G {z,a} := by
    exact (tests _).2 ⟨⟨z,by simp,zA⟩,⟨z,by simp,zB⟩,⟨a,by simp,ha⟩⟩
  have nox : x ∉ ({z,a} : Finset _) := by
    have nz := (mem_erase.mp (mem_sdiff.mp (xV hz)).1).1
    have nx := (mem_erase.mp (cV ha)).1
    simp [nz.symm,nx.symm]
  have low := half_three_loss G (by omega) sizeV three (fun _ h => rank h) supp lower
  have delta : B \ A={b} := by ext i; simp only [B,A,mem_sdiff,mem_insert,mem_singleton]; grind
  have two := pair_loss_identity (r := k-1) aV bV asz bsz
  rw [sizeV,delta,card_singleton,show 2*k-k=k by omega,Nat.choose_self,Nat.choose_symm (show 1≤k by omega),Nat.choose_one_right] at two
  have one := half_single_loss (by omega) sizeV cs cV
  have union : G=({A,B} : Family _) ∪ {C} := by ext; simp [G]
  have high := card_union_le (misses V (k-1) {A,B}) (misses V (k-1) {C})
  rw [← misses_union,← union] at high
  refine ⟨G,three,supp,rank,inter,lower,⟨{z,a},card_pair za,nox,cw⟩,?_⟩
  change (misses V (k-1) G).card+1=3*k; omega

theorem half_tau_three_maximum {k n : ℕ} (hk : 7≤k) (ground : n=2*k+1) :
    ∃ (x : Fin n) (G F : Family (Fin n)), G.card=3 ∧ F=star univ x (k-1) G ∧ HalfAdmissible n k 3 F ∧
      (∃ D, D.card=3 ∧ Covers F D) ∧ F.card+(3*k-4)=(2*k).choose (k-1) ∧
      ∀ H, HalfAdmissible n k 3 H → H.card≤F.card := by
  let x : Fin n := ⟨0,by omega⟩
  obtain ⟨G,three,supp,rank,inter,lower,⟨D,d,xD,cover⟩,cost⟩ := three_witness hk ground x
  obtain ⟨ok,cnt⟩ := completion_parts x G (by omega) ground (by omega) (by omega : 2<k) supp rank inter lower
  let F := star univ x (k-1) G
  change F.card+_=_ at cnt
  have eq : F.card+(3*k-4)=(2*k).choose (k-1) := by omega
  refine ⟨x,G,F,three,rfl,ok,⟨insert x D,by rw [card_insert_of_notMem xD,d],covers_star cover⟩,eq,?_⟩
  intro H ad
  by_cases sm : ∃ y,(away H y).card≤k
  · obtain ⟨y,small⟩ := sm
    let V := (univ : Finset (Fin n)).erase y; let M := away H y
    have sub (A) (hA : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp hA).2⟩
    have v : V.card=2*k := by simp [V,card_erase_of_mem,ground]
    have gap := half_small_three_gap M hk v (fun A h => ad.1 (mem_away.mp h).1) sub
      (fun A ha B hb => ad.2.1 (mem_away.mp ha).1 (mem_away.mp hb).1) (coverAtLeast_away ad.2.2) small
    have included := card_le_card (subset_star_away (x := y) (V := univ) (r := k-1) (fun _ _ => subset_univ _)
      (show (H : Set (Finset (Fin n))).Sized (k-1+1) by rw [show k-1+1=k by omega]; exact ad.1) ad.2.1)
    rw [card_star _ _ _ _ (fun A h => (mem_away.mp h).2)] at included
    change H.card≤M.card+(coversOf V (k-1) M).card at included
    have total := covers_add_misses V (k-1) M; rw [v] at total; omega
  · push Not at sm
    have b := frankl_kupavskii_zakharov (k := k) (u := k-1) (by omega) (by omega) (by omega) H ad.1 ad.2.1
      (by intro y; rw [show n-(k-1)-1=k+1 by omega,show k-(k-1)=1 by omega,Nat.choose_one_right]; exact sm y)
    rw [show n-1=2*k by omega,show n-(k-1)-1=k+1 by omega,show k-(k-1)=1 by omega,Nat.choose_one_right,
      show (k+1).choose (k-1)=(k+1).choose 2 from Nat.choose_symm_of_eq_add (by omega)] at b
    have num := Nat.choose_succ_right_eq (k+1) 1
    simp only [Nat.choose_one_right,Nat.reduceAdd,Nat.add_sub_cancel] at num
    have poly := Nat.mul_le_mul_right k hk
    have price : 4*k≤(k+1).choose 2 := by nlinarith only [poly,num]
    omega

end Tau4Covering
