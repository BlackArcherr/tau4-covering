module

public import Tau4Covering.LongStructure
public import Tau4Covering.DefectNumbers
public import Tau4Covering.PeelingTail

/-! # Transversals missing a common part (Lemmas 6.1–6.3) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def petals (X : Finset α) (S : Family α) := S.image (· \ X)

/-- The petals remaining after removal of the full heart have no common
point. This is the covering-number statement used in Lemma 6.3. -/
theorem petals_cover_two (V : Finset α) (S : Family α) (hne : S.Nonempty)
    (hV : ∀ A ∈ S, A ⊆ V) : CoverAtLeast (petals (heart V S) S) 2 := by
  intro D hD
  obtain ⟨A,ha⟩ := hne
  have hits (E) (hE : E ∈ S) := hD (E \ heart V S) (mem_image_of_mem _ hE)
  obtain ⟨p,hp,hpA⟩ := hits A ha
  have pos := card_pos.mpr ⟨p,hp⟩
  by_contra! hsmall
  obtain ⟨x,hx⟩ := card_eq_one.mp (by omega : D.card=1)
  have he (E) (hE : E ∈ S) : x ∈ E \ heart V S := by
    obtain ⟨y,hy,hy'⟩ := hits E hE
    rw [hx,mem_singleton] at hy
    exact hy ▸ hy'
  have hxA := mem_sdiff.mp (he A ha)
  exact hxA.2 (mem_filter.mpr ⟨hV A ha hxA.1,fun E h => (mem_sdiff.mp (he E h)).1⟩)

private theorem miss_point_of_cover_two {G : Family α} (ht : CoverAtLeast G 2) (p : α) :
    ∃ Q ∈ G, p ∉ Q := by
  by_contra! h
  have := ht {p} (fun E he => ⟨p,mem_singleton_self _,h E he⟩)
  simp at this

private theorem miss_pair_of_cover_three {M : Family α} (ht : CoverAtLeast M 3) (p q : α) :
    ∃ E ∈ M, p ∉ E ∧ q ∉ E := by
  by_contra! h
  have hh := ht {p,q} (fun E he => by
    by_cases hp : p ∈ E
    · exact ⟨p,by simp,hp⟩
    · exact ⟨q,by simp,h E he hp⟩)
  have := card_le_two (a := p) (b := q); omega

/-- Count covers meeting rank-c petals by two petal branches and one
rank-k branch. -/
theorem tail_branch_bound (W : Finset α) (F G M : Family α) {r c k : ℕ}
    (hF : F ⊆ W.powersetCard r) (hr : 3 ≤ r)
    (hitG : ∀ D ∈ F, Covers G D) (hitM : ∀ D ∈ F, Covers M D)
    (hG : G.Nonempty) (two : CoverAtLeast G 2) (three : CoverAtLeast M 3)
    (rankG : ∀ A ∈ G, A.card ≤ c) (rankM : ∀ E ∈ M, E.card ≤ k) :
    F.card ≤ c^2*k*(W.card-3).choose (r-3) := by
  let B := (W.card-3).choose (r-3)
  obtain ⟨P,hP⟩ := hG
  have last (x y : α) (hne : x ≠ y) : (extensions F {x,y}).card ≤ k*B := by
    obtain ⟨E,he,hx,hy⟩ := miss_pair_of_cover_three three x y
    have hh := extensions_le_branches F {x,y} E (fun D hd => by
      obtain ⟨z,hz,hE⟩ := hitM D (mem_extensions.mp hd).1 E he
      exact ⟨z,hE,hz⟩) B (by
        intro z hz
        have hcard : (insert z ({x,y} : Finset α)).card=3 := card_triple_eq_three_iff.mpr
          ⟨fun h => hx (h ▸ hz),fun h => hy (h ▸ hz),hne⟩
        by_cases hsub : insert z {x,y} ⊆ W
        · simpa only [hcard] using extensions_binom hF hsub (hcard.trans_le hr)
        · have hempty : extensions F (insert z {x,y}) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro D hD
            obtain ⟨hD,hs⟩ := mem_extensions.mp hD
            exact hsub (hs.trans (mem_powersetCard.mp (hF hD)).1)
          simp [hempty])
    exact hh.trans (Nat.mul_le_mul_right _ (rankM E he))
  have second (x : α) : (extensions F {x}).card ≤ c*(k*B) := by
    obtain ⟨Q,hQ,hx⟩ := miss_point_of_cover_two two x
    have hh := extensions_le_branches F {x} Q (fun D hd => by
      obtain ⟨z,hz,hq⟩ := hitG D (mem_extensions.mp hd).1 Q hQ
      exact ⟨z,hq,hz⟩) (k*B) (fun y hy => last y x (fun h => hx (h ▸ hy)))
    exact hh.trans (Nat.mul_le_mul_right _ (rankG Q hQ))
  have hh := extensions_le_branches F ∅ P (fun D hd => by
    obtain ⟨z,hz,hp⟩ := hitG D (mem_extensions.mp hd).1 P hP
    exact ⟨z,hp,hz⟩) (c*(k*B)) (fun x _ => by simpa using second x)
  have h := hh.trans (Nat.mul_le_mul_right _ (rankG P hP))
  simpa [extensions,Nat.pow_two,Nat.mul_assoc,B] using h

/-- All three tail estimates, including zero tail for a part that is itself an edge. -/
theorem general_part_tail_bound {V : Finset α} {M S : Family α} {k : ℕ} (hk : 4 ≤ k)
    (hn : 3*k ≤ V.card) (hS : S ⊆ M) (hne : S.Nonempty) (ht : CoverAtLeast M 3)
    (rank : ∀ E ∈ M, E.card=k) (hV : ∀ E ∈ M, E ⊆ V) :
    (coversOf (V \ heart V S) (k-1) M).card ≤ tailBound (V.card-k) k (k-(heart V S).card) := by
  let X := heart V S
  let c := k-X.card
  let v := V.card-k
  let G := petals X S
  let W := V \ X
  let F := coversOf W (k-1) M
  obtain ⟨A,hA⟩ := hne
  have hX : X ⊆ A := heart_subset hA
  have hXv : X ⊆ V := heart_subset_ground ..
  have hxc : X.card ≤ k := (card_le_card hX).trans_eq (rank A (hS hA))
  have wc : W.card=v+c := by rw [show W.card=_ from card_sdiff_of_subset hXv]; dsimp [v,c]; omega
  have hGc {E} (he : E ∈ G) : E.card=c := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp he
    rw [card_sdiff_of_subset (heart_subset hB),rank _ (hS hB)]
  have gne : G.Nonempty := ⟨_,mem_image_of_mem _ hA⟩
  have two := petals_cover_two V S ⟨A,hA⟩ (fun E h => hV _ (hS h))
  have covered {D} (hd : D ∈ F) : Covers G D := by
    intro E he
    obtain ⟨P,hP,rfl⟩ := mem_image.mp he
    obtain ⟨a,ha,haP⟩ := (mem_coversOf.mp hd).2.2 P (hS hP)
    exact ⟨a,ha,mem_sdiff.mpr ⟨haP,(mem_sdiff.mp ((mem_coversOf.mp hd).1 ha)).2⟩⟩
  have fsub : F ⊆ W.powersetCard (k-1) := filter_subset ..
  have bnd := tail_branch_bound W F G M fsub (by omega) (fun _ h => covered h)
    (fun _ h => (mem_coversOf.mp h).2.2) gne two ht (fun _ h => (hGc h).le) (fun _ h => (rank _ h).le)
  rw [wc,show k-1-3=k-4 by omega] at bnd
  change F.card ≤ tailBound v k c
  by_cases z : c=0
  · have eq : X=A := eq_of_subset_of_card_le hX (by dsimp [c] at z; rw [rank _ (hS hA)]; omega)
    have empty : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro D hd
      obtain ⟨p,hp,hA⟩ := (mem_coversOf.mp hd).2.2 _ (hS hA)
      exact (mem_sdiff.mp ((mem_coversOf.mp hd).1 hp)).2 (eq.symm ▸ hA)
    simp [empty,z,tailBound]
  by_cases one : c=1
  · obtain ⟨P,hP⟩ := gne
    obtain ⟨p,hp⟩ := card_eq_one.mp ((hGc hP).trans one)
    obtain ⟨Q,hQ,hnp⟩ := miss_point_of_cover_two two p
    obtain ⟨q,hq⟩ := card_eq_one.mp ((hGc hQ).trans one)
    have hn' : p ≠ q := by intro h; exact hnp (by simp [hq,h])
    have incl : F ⊆ extensions F {p,q} := by
      intro D hd
      have hh := covered hd P hP
      have hh' := covered hd Q hQ
      rw [hp] at hh; rw [hq] at hh'
      obtain ⟨a,ha,ha'⟩ := hh; obtain ⟨b,hb,hb'⟩ := hh'
      exact mem_extensions.mpr ⟨hd,insert_subset ((mem_singleton.mp ha') ▸ ha) (singleton_subset_iff.mpr ((mem_singleton.mp hb') ▸ hb))⟩
    have inn {P : Finset α} (h : P ∈ G) : P ⊆ W := by
      obtain ⟨E,he,rfl⟩ := mem_image.mp h
      exact Finset.sdiff_subset_sdiff_left X (hV _ (hS he))
    have pW : p ∈ W := inn hP (by simp [hp])
    have qW : q ∈ W := inn hQ (by simp [hq])
    have small := (card_le_card incl).trans (extensions_binom fsub
      (insert_subset pW (singleton_subset_iff.mpr qW)) (by rw [card_pair hn']; omega))
    rw [wc,one,card_pair hn',show v+1-2=v-1 by omega,show k-1-2=k-3 by omega] at small
    rw [one] at bnd ⊢
    simpa [tailBound,show v+1-3=v-2 by omega] using And.intro small bnd
  · obtain ⟨E,hE⟩ := gne
    have incl : F ⊆ coversOf W (k-1) G := fun D h => mem_coversOf.mpr
      ⟨(mem_coversOf.mp h).1,(mem_coversOf.mp h).2.1,covered h⟩
    have box := cover_le_box_edge W G E hE c c 1 (k-1) (fun _ h => (hGc h).le) two
      ((card_le_card inter_subset_left).trans (hGc hE).le) (by dsimp [c,v] at *; omega)
    rw [wc] at box
    have hh : F.card ≤ boxCount (v+c) (k-1) [c,c] := (card_le_card incl).trans box
    simp [tailBound,z,one,hh,bnd]

theorem part_tail_bound {V : Finset α} {M S : Family α} {k : ℕ} (hk : 1000 ≤ k)
    (hn : 12*k-1 ≤ V.card) (hS : S ⊆ M) (hne : S.Nonempty) (ht : CoverAtLeast M 3)
    (rank : ∀ E ∈ M, E.card=k) (hV : ∀ E ∈ M, E ⊆ V) :
    (coversOf (V \ heart V S) (k-1) M).card ≤ tailBound (V.card-k) k (k-(heart V S).card) :=
  general_part_tail_bound (by omega) (by omega) hS hne ht rank hV

end Tau4Covering
