module

public import Tau4Covering.ExtraEdge
public import Tau4Covering.BoxComparison
public import Tau4Covering.ReferenceCount

/-! # The loss from an extra intersecting core edge (Lemma 9.1) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

private theorem two_block_price {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : k ≤ a+b) (v r : ℕ) :
    boxCount v r [1,k-1] ≤ boxCount v r [a,b] := by
  have cmp (a b : ℕ) (h : 1 ≤ a) (hle : a ≤ b) (sum : k ≤ a+b) :
      boxCount v r [1,k-1] ≤ boxCount v r [a,b] :=
    (box_mono_blocks _ _ (.cons le_rfl (.cons (Nat.sub_le_sub_right sum 1) .nil))).trans
      (box_balance h hle v r [])
  rcases le_total a b with h | h
  · exact cmp a b ha h hs
  · rw [box_perm (List.Perm.swap b a [])]; exact cmp b a hb h (by omega)

private theorem three_block_price {a b c k v : ℕ} (hk : 7 ≤ k)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (total : 2*k-3 ≤ a+b+c) :
    boxCount (v-2) (k-3) [k-1] ≤ boxCount v (k-1) [a,b,c] := by
  have bound (i j l : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 1 ≤ l) (sum : k ≤ j+l) :
      boxCount (v-2) (k-3) [k-1] ≤ boxCount v (k-1) [i,j,l] := by
    have mono := box_mono_blocks v (k-1) (List.Forall₂.cons hi (.cons (le_refl j) (.cons (le_refl l) .nil)))
    rw [show k-1=(k-2)+1 by omega,box_one] at mono
    have bnd := two_block_price hj hl sum (v-1) (k-2)
    rw [show k-2=(k-3)+1 by omega,box_one,show v-1-1=v-2 by omega] at bnd
    rw [show k-2+1=k-1 by omega] at mono
    rw [show k-3+1=k-2 by omega] at bnd
    exact bnd.trans mono
  by_cases h : k ≤ b+c
  · exact bound a b c ha hb hc h
  by_cases h' : k ≤ a+c
  · rw [box_perm (List.Perm.swap b a [c])]; exact bound b a c hb ha hc h'
  have perm : boxCount v (k-1) [a,b,c] = boxCount v (k-1) [c,a,b] :=
    box_perm (List.perm_middle (a := c) (l₁ := [a,b]) (l₂ := [])) _ _
  rw [perm]; exact bound c a b hc ha hb (by omega)

private theorem full_block_loss (V A : Finset α) (X Y Z : Block α) {k : ℕ} (hk : 7 ≤ k)
    (yV : Y.pts ⊆ V) (zV : Z.pts ⊆ V)
    (sx : X.pts.card=k-1) (sz : Z.pts.card=k-1) (sa : A.card=k)
    (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts)
    (full : X.pts ⊆ A) (outside : A ∉ Config.edges X Y)
    (hit : ∀ B ∈ Config.edges Y Z, ¬Disjoint A B) :
    boxCount ((V \ A).card-2) (k-3) [k-1] ≤
      (coversOf (V \ A) (k-1) (Config.edges X Y ∪ Config.edges Y Z ∪ Config.edges Z X)).card := by
  obtain ⟨w,hw⟩ := card_eq_one.mp (show (A \ X.pts).card=1 by rw [card_sdiff_of_subset full,sa,sx]; omega)
  have he : A=insert w X.pts := by
    calc A = (A \ X.pts) ∪ X.pts := (sdiff_union_of_subset full).symm
         _ = insert w X.pts := by rw [hw,singleton_union]
  have wy : w ∈ Y.pts := by
    by_contra hn
    have force (z : α) (hz : z ∈ Z.pts) (h : insert z Y.pts ∈ Config.edges Y Z) : w=z := by
      obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp (hit _ h)
      rw [he] at hu
      rcases mem_insert.mp hu with rfl | hx
      · exact (mem_insert.mp hu').resolve_right hn
      · rcases mem_insert.mp hu' with rfl | hy
        · exact False.elim (disjoint_left.mp zx hz hx)
        · exact False.elim (disjoint_left.mp xy hx hy)
    exact Z.ne ((force _ Z.hp (by simp [Config.edges])).symm.trans (force _ Z.hq (by simp [Config.edges])))
  have zW : Z.pts ⊆ V \ A := by
    intro u hu; refine mem_sdiff.mpr ⟨zV hu,?_⟩
    rw [he]; intro h; rcases mem_insert.mp h with rfl | hx
    · exact disjoint_left.mp yz wy hu
    · exact disjoint_left.mp zx hu hx
  let I : Finset α := {Y.p,Y.q}
  have pair : I.card=2 := card_pair Y.ne
  have pW : I ⊆ (V \ A) \ Z.pts := by
    intro u hu
    have uy : u ∈ Y.pts := by rcases mem_insert.mp hu with rfl | h <;> simp_all [Y.hp,Y.hq]
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨yV uy,?_⟩,disjoint_left.mp yz uy⟩
    rw [he]; intro h; rcases mem_insert.mp h with rfl | hx
    · apply outside; rcases mem_insert.mp hu with rfl | h <;> simp_all [Config.edges]
    · exact disjoint_left.mp xy hx uy
  have incl : requiredHit (V \ A) I Z.pts (k-1) ⊆
      coversOf (V \ A) (k-1) (Config.edges X Y ∪ Config.edges Y Z ∪ Config.edges Z X) := by
    intro P hP
    obtain ⟨hW,hc,hI,hZ⟩ := mem_requiredHit.mp hP
    refine mem_coversOf.mpr ⟨hW,hc,?_⟩
    simp only [Config.covers_union,Config.covers_edges]
    exact ⟨⟨Or.inr ⟨hI (by simp [I]),hI (by simp [I])⟩,Or.inl ⟨_,hI (by simp [I]),Y.hp⟩⟩,Or.inl hZ⟩
  have h := card_le_card incl
  rw [card_requiredHit _ _ _ _ pW zW (by omega),pair,sz,show k-1-2=k-3 by omega] at h
  have room := card_le_card (show I ∪ Z.pts ⊆ V \ A from union_subset (pW.trans sdiff_subset) zW)
  rw [card_union_of_disjoint (disjoint_left.mpr (fun x hx hz => (mem_sdiff.mp (pW hx)).2 hz)),pair,sz] at room
  rw [box_single _ _ _ (by omega),show (V \ A).card-2-(k-1)=(V \ A).card-(k-1)-2 by omega]
  exact h


/-- Count the covers of the six-edge reference core avoiding an extra edge. -/
theorem Config.avoiding_extra_lower {k : ℕ} (c : Config α k) (V A : Finset α) (hk : 7 ≤ k)
    (xV : c.X.pts ⊆ V) (yV : c.Y.pts ⊆ V) (zV : c.Z.pts ⊆ V)
    (sa : A.card=k) (outside : A ∉ c.core) (hit : ∀ B ∈ c.core, ¬Disjoint A B) :
    boxCount ((V \ A).card-2) (k-3) [k-1] ≤ (coversOf (V \ A) (k-1) c.core).card := by
  let W := V \ A
  obtain ⟨sx,sy,sz⟩ := c.sizes
  have rot (X Y Z : Block α) : Config.edges X Y ∪ Config.edges Y Z ∪ Config.edges Z X =
    Config.edges Y Z ∪ Config.edges Z X ∪ Config.edges X Y := by ext; simp; tauto
  have e₀ : c.core = Config.edges c.X c.Y ∪ Config.edges c.Y c.Z ∪ Config.edges c.Z c.X := rfl
  have e₁ := e₀.trans (rot ..)
  have e₂ := e₁.trans (rot ..)
  by_cases hx : c.X.pts ⊆ A
  · rw [e₀] at outside hit ⊢
    exact full_block_loss V A _ _ _ hk yV zV sx sz sa c.xy c.yz c.zx hx
      (fun h => outside (mem_union_left _ (mem_union_left _ h)))
      (fun _ h => hit _ (mem_union_left _ (mem_union_right _ h)))
  by_cases hy : c.Y.pts ⊆ A
  · rw [e₁] at outside hit ⊢
    exact full_block_loss V A _ _ _ hk zV xV sy sx sa c.yz c.zx c.xy hy
      (fun h => outside (mem_union_left _ (mem_union_left _ h)))
      (fun _ h => hit _ (mem_union_left _ (mem_union_right _ h)))
  by_cases hz : c.Z.pts ⊆ A
  · rw [e₂] at outside hit ⊢
    exact full_block_loss V A _ _ _ hk xV yV sz sy sa c.zx c.xy c.yz hz
      (fun h => outside (mem_union_left _ (mem_union_left _ h)))
      (fun _ h => hit _ (mem_union_left _ (mem_union_right _ h)))
  let X := c.X.pts \ A
  let Y := c.Y.pts \ A
  let Z := c.Z.pts \ A
  have xy : Disjoint X Y := c.xy.mono sdiff_subset sdiff_subset
  have yz : Disjoint Y Z := c.yz.mono sdiff_subset sdiff_subset
  have zx : Disjoint Z X := c.zx.mono sdiff_subset sdiff_subset
  have sum : 2*k-3 ≤ X.card+Y.card+Z.card := by
    have hu := le_card_sdiff A (c.X.pts ∪ c.Y.pts ∪ c.Z.pts)
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨c.zx.symm,c.yz⟩),
      card_union_of_disjoint c.xy,sx,sy,sz,sa,union_sdiff_distrib,union_sdiff_distrib] at hu
    change _ ≤ (X ∪ Y ∪ Z).card at hu
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zx.symm,yz⟩),card_union_of_disjoint xy] at hu
    omega
  have h := three_block_price (v := W.card) hk (card_pos.mpr (sdiff_nonempty.mpr hx))
    (card_pos.mpr (sdiff_nonempty.mpr hy)) (card_pos.mpr (sdiff_nonempty.mpr hz)) sum
  have count := card_disjoint_blocks W [X,Y,Z] (k-1) (by
    simp only [List.mem_cons,List.mem_nil_iff,or_false]; rintro B (rfl|rfl|rfl)
    exacts [sdiff_subset_sdiff_left A xV,sdiff_subset_sdiff_left A yV,sdiff_subset_sdiff_left A zV])
    (by simpa using And.intro (And.intro xy zx.symm) yz)
  have incl : coversOf W (k-1) [X,Y,Z].toFinset ⊆ coversOf W (k-1) c.core := by
    intro P hP
    obtain ⟨hW,hc,hcover⟩ := mem_coversOf.mp hP
    have lift {S : Finset α} (hs : S \ A ∈ [X,Y,Z].toFinset) : ∃ a ∈ P, a ∈ S := by
      obtain ⟨a,ha,ha'⟩ := hcover _ hs; exact ⟨a,ha,(mem_sdiff.mp ha').1⟩
    refine mem_coversOf.mpr ⟨hW,hc,?_⟩
    simp only [Config.core,Config.covers_union,Config.covers_edges]
    exact ⟨⟨Or.inl (lift (by simp [X])),Or.inl (lift (by simp [Y]))⟩,Or.inl (lift (by simp [Z]))⟩
  change (coversOf W (k-1) [X,Y,Z].toFinset).card = boxCount W.card (k-1) [X.card,Y.card,Z.card] at count
  exact h.trans (count.symm.le.trans (card_le_card incl))

/-- Lemma 9.1. The loss is D₂, the one-block count on v−2 points. -/
theorem Config.sharp_extra_edge_loss {n k : ℕ} (c : Config (Fin n) k) (hk : 7 ≤ k)
    (G : Family (Fin n)) (hc : c.core ⊂ G) (size : (G : Set (Finset (Fin n))).Sized k)
    (hi : (G : Set (Finset (Fin n))).Intersecting) (out : ∀ A ∈ G, c.center ∉ A) :
    (coversOf (univ.erase c.center) (k-1) G).card + boxCount (n-1-k-2) (k-3) [k-1] ≤
      (coversOf (univ.erase c.center) (k-1) c.core).card := by
  obtain ⟨A,ha,hn⟩ := (ssubset_iff_of_subset hc.subset).mp hc
  let V := (univ : Finset (Fin n)).erase c.center
  have base {D : Finset (Fin n)} (h : c.center ∉ D) : D ⊆ V := subset_erase.mpr ⟨subset_univ _,h⟩
  have floor := c.avoiding_extra_lower V A hk (base c.outside.1) (base c.outside.2.1) (base c.outside.2.2)
    (size ha) hn (fun _ hb => hi ha (hc.subset hb))
  rw [card_sdiff_of_subset (base (out _ ha)),size ha,show V.card=n-1 by simp [V,card_erase_of_mem]] at floor
  have sub : coversOf (V \ A) (k-1) c.core ⊆ coversOf V (k-1) c.core \ coversOf V (k-1) G := by
    intro P hP
    obtain ⟨hW,hsize,hit⟩ := mem_coversOf.mp hP
    refine mem_sdiff.mpr ⟨mem_coversOf.mpr ⟨hW.trans sdiff_subset,hsize,hit⟩,?_⟩
    intro h; obtain ⟨a,haP,haA⟩ := (mem_coversOf.mp h).2.2 A ha
    exact (mem_sdiff.mp (hW haP)).2 haA
  have count := card_sdiff_add_card_eq_card (coversOf_antitone (V := V) (r := k-1) hc.subset)
  have b := floor.trans (card_le_card sub)
  change (coversOf V (k-1) G).card + _ ≤ (coversOf V (k-1) c.core).card
  omega

end Tau4Covering
