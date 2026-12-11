module

public import Tau4Covering.CyclicPairs
public import Tau4Covering.ClusterLoss

/-! # The exact support and deficit of the three-pair construction -/

@[expose] public section

namespace Tau4Covering.CyclicPairs
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

structure PetalSize (C : Part α) (d : ℕ) : Prop where
  left : C.left.card=d
  right : C.right.card=d

private theorem oriented {E : Finset α} (X Y : Part α) {d : ℕ} (size : PetalSize Y d) (he : E ∈ pair X Y) :
    ∃ P, P ⊆ Y.pts ∧ P.card=d ∧ E=X.pts ∪ P := by
  rcases (show E=X.pts ∪ Y.left ∨ E=X.pts ∪ Y.right by simpa [pair] using he) with h|h
  · exact ⟨_,Y.lsub,size.left,h⟩
  · exact ⟨_,Y.rsub,size.right,h⟩

private theorem pair_rank {k d : ℕ} (X Y : Part α) (xy : Disjoint X.pts Y.pts)
    (size : PetalSize Y d) (count : X.pts.card+d=k) {E} (he : E ∈ pair X Y) : E.card=k := by
  obtain ⟨P,sub,sz,rfl⟩ := oriented X Y size he; rwa [card_union_of_disjoint (xy.mono_right sub),sz]

private theorem oriented_inter {k s t : ℕ} (X Y Z : Part α) (xy : Disjoint X.pts Y.pts)
    (_yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts) (a : PetalSize Y s) (b : PetalSize Z t)
    {A B : Finset α} (ha : A ∈ pair X Y) (hb : B ∈ pair Y Z) (sizeB : B.card=k) :
    (B \ A).card=k-s := by
  obtain ⟨P,py,ps,rfl⟩ := oriented X Y a ha
  obtain ⟨Q,qz,qs,rfl⟩ := oriented Y Z b hb
  have int : (Y.pts ∪ Q) ∩ (X.pts ∪ P)=P := by
    ext z; simp only [mem_inter,mem_union]
    have h₁ : z ∈ X.pts → z ∉ Y.pts := fun h => disjoint_left.mp xy h
    have h₂ : z ∈ Z.pts → z ∉ X.pts := fun h => disjoint_left.mp zx h
    have py₀ : z ∈ P → z ∈ Y.pts := fun h => py h
    have qz₀ : z ∈ Q → z ∈ Z.pts := fun h => qz h
    grind
  have cnt := card_sdiff_add_card_inter (Y.pts ∪ Q) (X.pts ∪ P)
  rw [int,ps,sizeB] at cnt; omega

private theorem pair_loss {V : Finset α} {k d r : ℕ} (X Y : Part α) (xy : Disjoint X.pts Y.pts)
    (vx : X.pts ⊆ V) (vy : Y.pts ⊆ V) (h : PetalSize Y d) (sz : X.pts.card+d=k) :
    (misses V r (pair X Y)).card+(V.card-k-d).choose r=2*(V.card-k).choose r := by
  let A := X.pts ∪ Y.left; let B := X.pts ∪ Y.right
  have same : B \ A=Y.right := by
    ext z; simp only [A,B,mem_sdiff,mem_union]
    have h₁ : z ∈ X.pts → z ∉ Y.pts := fun h => disjoint_left.mp xy h
    have h₂ : z ∈ Y.left → z ∉ Y.right := fun h => disjoint_left.mp Y.separate h
    have h₃ : z ∈ Y.right → z ∈ Y.pts := fun h => Y.rsub h
    grind
  have e := pair_loss_identity (r := r) (union_subset vx (Y.lsub.trans vy)) (union_subset vx (Y.rsub.trans vy))
    (pair_rank X Y xy h sz (by simp [A,pair] : A ∈ pair X Y)) (pair_rank X Y xy h sz (by simp [B,pair] : B ∈ pair X Y))
  change (misses V r (pair X Y)).card+(V.card-k-(B \ A).card).choose r=_ at e
  rwa [same,h.right] at e

private theorem misses_separate {V : Finset α} {k d e : ℕ} (X Y Z : Part α)
    (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts)
    (vx : X.pts ⊆ V) (vy : Y.pts ⊆ V) (vz : Z.pts ⊆ V) (a : PetalSize Y d) (b : PetalSize Z e)
    (x : X.pts.card+d=k) (y : Y.pts.card+e=k) (half : 2*d<k) (n : 2*(V.card+1)<5*k+1) :
    Disjoint (misses V (k-1) (pair X Y)) (misses V (k-1) (pair Y Z)) := by
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  apply card_eq_zero.mp
  apply Nat.eq_zero_of_le_zero
  apply misses_inter_le (q := 0)
  intro A hA B hB
  have sa := pair_rank X Y xy a x hA; have sb := pair_rank Y Z yz b y hB
  have c := oriented_inter X Y Z xy yz zx a b hA hB sb
  obtain ⟨P,py,_,aP⟩ := oriented X Y a hA; obtain ⟨Q,qz,_,bQ⟩ := oriented Y Z b hB
  have subA : A ⊆ V := aP ▸ union_subset vx (py.trans vy)
  have subB : B ⊆ V := bQ ▸ union_subset vy (qz.trans vz)
  have dpos : 0<d := a.left ▸ card_pos.mpr Y.ln
  rw [avoiding_pair_card _ subA subB,sa,c,Nat.choose_eq_zero_of_lt (by omega)]

/-- In the range n < (5k+1)/2 the six avoidance losses overlap only within
the three designated pairs. N is the size of the ground after removing the centre. -/
theorem exact_deficit {V : Finset α} {k d₁ d₂ d₃ : ℕ} (X Y Z : Part α)
    (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts)
    (vx : X.pts ⊆ V) (vy : Y.pts ⊆ V) (vz : Z.pts ⊆ V)
    (a : PetalSize Y d₁) (b : PetalSize Z d₂) (c : PetalSize X d₃)
    (x : X.pts.card+d₁=k) (y : Y.pts.card+d₂=k) (z : Z.pts.card+d₃=k)
    (n : 2*(V.card+1)<5*k+1) :
    let r := k-1
    let B := V.card-k
    (misses V r (core X Y Z)).card+(B-d₁).choose r+(B-d₂).choose r+(B-d₃).choose r=6*B.choose r := by
  have half (A : Part α) (d e : ℕ) (s : PetalSize A d) (sz : A.pts.card+e=k) (pos : 0<e) : 2*d<k := by
    have m := card_le_card (union_subset A.lsub A.rsub)
    rw [card_union_of_disjoint A.separate,s.left,s.right] at m; omega
  have rp₁ : 0<d₁ := a.left ▸ card_pos.mpr Y.ln
  have rp₂ : 0<d₂ := b.left ▸ card_pos.mpr Z.ln
  have rp₃ : 0<d₃ := c.left ▸ card_pos.mpr X.ln
  have h₁ := misses_separate X Y Z xy yz zx vx vy vz a b x y (half Y d₁ d₂ a y rp₂) n
  have h₂ := misses_separate Y Z X yz zx xy vy vz vx b c y z (half Z d₂ d₃ b z rp₃) n
  have h₃ := misses_separate Z X Y zx xy yz vz vx vy c a z x (half X d₃ d₁ c x rp₁) n
  have l₁ := pair_loss (r := k-1) X Y xy vx vy a x
  have l₂ := pair_loss (r := k-1) Y Z yz vy vz b y
  have l₃ := pair_loss (r := k-1) Z X zx vz vx c z
  simp only [core,misses_union,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h₃.symm,h₂⟩),card_union_of_disjoint h₁]
  omega

/-- The uniformity and support-size assertions hold on arbitrary ambient grounds. -/
theorem uniform_support {k d₁ d₂ d₃ : ℕ} (X Y Z : Part α)
    (xy : Disjoint X.pts Y.pts) (yz : Disjoint Y.pts Z.pts) (zx : Disjoint Z.pts X.pts)
    (a : PetalSize Y d₁) (b : PetalSize Z d₂) (c : PetalSize X d₃)
    (x : X.pts.card+d₁=k) (y : Y.pts.card+d₂=k) (z : Z.pts.card+d₃=k) :
    ((core X Y Z : Family α) : Set (Finset α)).Sized k ∧ (core X Y Z).biUnion id=X.pts ∪ Y.pts ∪ Z.pts ∧
    ((core X Y Z).biUnion id).card+d₁+d₂+d₃=3*k := by
  have supp : (core X Y Z).biUnion id=X.pts ∪ Y.pts ∪ Z.pts := by
    ext i
    simp only [core,pair,union_biUnion,biUnion_insert,singleton_biUnion,id_eq,mem_union]
    have a₁ : i ∈ X.left → i ∈ X.pts := fun h => X.lsub h
    have a₂ : i ∈ X.right → i ∈ X.pts := fun h => X.rsub h
    have b₁ : i ∈ Y.left → i ∈ Y.pts := fun h => Y.lsub h
    have b₂ : i ∈ Y.right → i ∈ Y.pts := fun h => Y.rsub h
    have c₁ : i ∈ Z.left → i ∈ Z.pts := fun h => Z.lsub h
    have c₂ : i ∈ Z.right → i ∈ Z.pts := fun h => Z.rsub h
    aesop
  refine ⟨?_,supp,?_⟩
  · intro E he
    rcases mem_union.mp he with h|h
    · rcases mem_union.mp h with h|h
      · exact pair_rank X Y xy a x h
      · exact pair_rank Y Z yz b y h
    · exact pair_rank Z X zx c z h
  · rw [supp,card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨zx.symm,yz⟩),card_union_of_disjoint xy]; omega

end Tau4Covering.CyclicPairs
