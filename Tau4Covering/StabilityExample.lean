module

public import Tau4Covering.Stability
public import Tau4Covering.StarCentre

/-! # A seven-edge perturbation outside every copy of C₄ (Example 9.2) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private theorem extensions_away {n k : ℕ} (x y : Fin n) (ne : y ≠ x) (G : Family (Fin n)) (D : Finset (Fin n))
    (dk : D.card=3) (cov : Covers G D) (dx : x ∉ D) (dy : y ∉ D) (hk : 4 ≤ k) :
    (n-5).choose (k-4) ≤ (away (star univ x (k-1) G) y).card := by
  let V := ((univ : Finset (Fin n)).erase x).erase y
  let T := (V.powersetCard (k-1)).filter (D ⊆ ·)
  have dv : D ⊆ V := subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _,dx⟩,dy⟩
  have v : V.card=n-2 := by simp [V,card_erase_of_mem,ne]; omega
  have cnt : T.card=(n-5).choose (k-4) := by
    rw [show T.card=_ from card_filter_powersetCard_subset D V (k-1) dv (by omega),dk,v,
      show n-2-3=n-5 by omega,show k-1-3=k-4 by omega]
  have sub : T.image (insert x) ⊆ away (star univ x (k-1) G) y := by
    intro E hE; obtain ⟨P,hP,rfl⟩ := mem_image.mp hE
    obtain ⟨hp,dP⟩ := mem_filter.mp hP
    obtain ⟨pV,pc⟩ := mem_powersetCard.mp hp
    have hc : Covers G P := fun A h => by obtain ⟨z,hz,hA⟩ := cov _ h; exact ⟨z,dP hz,hA⟩
    refine mem_away.mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_coversOf.mpr ⟨pV.trans (erase_subset ..),pc,hc⟩)),?_⟩
    exact fun h => (subset_erase.mp pV).2 ((mem_insert.mp h).resolve_left ne)
  have h := card_le_card sub
  rw [insert_image_card (S := T) (fun P hP => (subset_erase.mp ((mem_powersetCard.mp
    (mem_filter.mp hP).1).1.trans (erase_subset ..))).2),cnt] at h
  exact h

theorem stability_example {n k : ℕ} (hk : 8 ≤ k) (hn : 3*k-2 ≤ n) (c : Config (Fin n) k) :
    ∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧
      CoverAtLeast F 4 ∧ ¬ ContainedInCopy F c.family ∧
      F.card+boxCount (n-1-k-2) (k-3) [k-1]=c.family.card+1 ∧
      c.family.card < F.card+referenceTail (n-1-k) k := by
  let V := (univ : Finset (Fin n)).erase c.center
  obtain ⟨sx,sy,sz⟩ := c.sizes
  obtain ⟨y,hy⟩ := sdiff_nonempty_of_card_lt_card (show ({c.Y.p,c.Y.q} : Finset (Fin n)).card<c.Y.pts.card by
    rw [card_pair c.Y.ne,sy]; omega)
  obtain ⟨hyY,hyMarks⟩ := mem_sdiff.mp hy
  let A := insert y c.X.pts
  let M := insert A c.core
  let F := star univ c.center (k-1) M
  have vx : c.X.pts ⊆ V := subset_erase.mpr ⟨subset_univ _,c.outside.1⟩
  have vy : c.Y.pts ⊆ V := subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩
  have vz : c.Z.pts ⊆ V := subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩
  have yX : y ∉ c.X.pts := fun h => disjoint_left.mp c.xy h hyY
  have aV : A ⊆ V := insert_subset (vy hyY) vx
  have ca : A.card=k := by simp [A,yX,sx]; omega
  have outside : A ∉ c.core := by
    have mark (z : Fin n) (h : A=insert z c.X.pts) : y=z :=
      ((mem_insert.mp (h ▸ mem_insert_self y c.X.pts))).resolve_right yX
    have other (B : Finset (Fin n)) (dis : Disjoint B c.X.pts) (sizeB : B.card=k-1)
        (z : Fin n) (eq : A=insert z B) : False := by
      have sub : B ⊆ A := by rw [eq]; exact subset_insert z B
      have one : B ⊆ {y} := fun a ha => mem_singleton.mpr ((mem_insert.mp (sub ha)).resolve_right (disjoint_left.mp dis ha))
      have h := card_le_card one; rw [card_singleton,sizeB] at h; omega
    intro h
    simp only [Config.core,Config.edges,mem_union,mem_insert,mem_singleton] at h
    rcases h with ((h|h)|(h|h))|(h|h)
    · exact hyMarks (by simp [mark _ h])
    · exact hyMarks (by simp [mark _ h])
    · exact other _ c.xy.symm sy _ h
    · exact other _ c.xy.symm sy _ h
    · exact other _ c.zx sz _ h
    · exact other _ c.zx sz _ h
  have seven : M.card=7 := by rw [show M.card=_ from card_insert_of_notMem outside,c.card_core]
  have rank : (M : Set (Finset (Fin n))).Sized k := by
    intro E h; rcases mem_insert.mp h with rfl|h; exacts [ca,c.core_sized (by omega) h]
  have sub (E) (h : E ∈ M) : E ⊆ V := by
    rcases mem_insert.mp h with rfl|h; exacts [aV,subset_erase.mpr ⟨subset_univ _,c.outside_core h⟩]
  have hits : Covers c.core A := by
    simp only [Config.core,Config.covers_union,Config.covers_edges]
    exact ⟨⟨Or.inl ⟨_,mem_insert_of_mem c.X.hp,c.X.hp⟩,Or.inl ⟨y,mem_insert_self ..,hyY⟩⟩,
      Or.inr ⟨mem_insert_of_mem c.X.hp,mem_insert_of_mem c.X.hq⟩⟩
  have intM : (M : Set (Finset (Fin n))).Intersecting := by
    intro P hP Q hQ
    rcases mem_insert.mp hP with rfl|hP <;> rcases mem_insert.mp hQ with rfl|hQ
    · exact not_disjoint_iff.mpr ⟨y,mem_insert_self ..,mem_insert_self ..⟩
    · exact not_disjoint_iff.mpr (hits _ hQ)
    · exact fun dis => (not_disjoint_iff.mpr (hits _ hP)) dis.symm
    · exact c.core_intersecting hP hQ
  have r : k-1+1=k := by omega
  have covM : CoverAtLeast M 3 := fun D h => c.core_coverAtLeast D (fun E hE => h _ (mem_insert_of_mem hE))
  have missZ : c.Z.pts ⊆ V \ A := by
    intro z h; apply mem_sdiff.mpr; refine ⟨vz h,?_⟩
    intro hz; rcases mem_insert.mp hz with rfl|hz
    · exact disjoint_left.mp c.yz hyY h
    · exact disjoint_left.mp c.zx h hz
  let I : Finset (Fin n) := {c.Y.p,c.Y.q}
  have pair : I.card=2 := card_pair c.Y.ne
  have pairV : I ⊆ (V \ A) \ c.Z.pts := by
    intro z h
    have inY : z ∈ c.Y.pts := by rcases mem_insert.mp h with rfl|hh <;> simp_all [c.Y.hp,c.Y.hq]
    apply mem_sdiff.mpr; refine ⟨mem_sdiff.mpr ⟨vy inY,?_⟩,disjoint_left.mp c.yz inY⟩
    intro hz; rcases mem_insert.mp hz with rfl|hz
    · exact hyMarks h
    · exact disjoint_left.mp c.xy hz inY
  have e : coversOf V (k-1) c.core \ coversOf V (k-1) M = requiredHit (V \ A) I c.Z.pts (k-1) := by
    ext P
    constructor
    · intro h
      obtain ⟨old,no⟩ := mem_sdiff.mp h
      obtain ⟨pV,pc,hit⟩ := mem_coversOf.mp old
      have avoid (a) (ha : a ∈ P) : a ∉ A := fun hA => no (mem_coversOf.mpr ⟨pV,pc,
        covers_insert_edge.mpr ⟨⟨a,ha,hA⟩,hit⟩⟩)
      have noX : ¬∃ a ∈ P, a ∈ c.X.pts := fun ⟨a,ha,hx⟩ => avoid _ ha (mem_insert_of_mem hx)
      have noMark : c.X.p ∉ P := fun hp => noX ⟨_,hp,c.X.hp⟩
      simp only [Config.core,Config.covers_union,Config.covers_edges] at hit
      obtain ⟨yp,yq⟩ := hit.1.1.resolve_left noX
      refine mem_requiredHit.mpr ⟨fun a ha => mem_sdiff.mpr ⟨pV ha,avoid _ ha⟩,pc,
        insert_subset yp (singleton_subset_iff.mpr yq),hit.2.resolve_right (fun h => noMark h.1)⟩
    · intro h
      obtain ⟨pW,pc,marks,meetZ⟩ := mem_requiredHit.mp h
      have pY := marks (show c.Y.p ∈ I by simp [I])
      have qY := marks (show c.Y.q ∈ I by simp [I])
      have hit : Covers c.core P := by
        simp only [Config.core,Config.covers_union,Config.covers_edges]
        exact ⟨⟨Or.inr ⟨pY,qY⟩,Or.inl ⟨_,pY,c.Y.hp⟩⟩,Or.inl meetZ⟩
      refine mem_sdiff.mpr ⟨mem_coversOf.mpr ⟨pW.trans sdiff_subset,pc,hit⟩,?_⟩
      intro hh
      obtain ⟨a,ha,hA⟩ := (mem_coversOf.mp hh).2.2 A (mem_insert_self ..)
      exact (mem_sdiff.mp (pW ha)).2 hA
  have loss := congrArg Finset.card e
  rw [card_requiredHit _ _ _ _ pairV missZ (by omega),pair,sz,card_sdiff_of_subset aV,ca,
    show V.card=n-1 by simp [V,card_erase_of_mem],show k-1-2=k-3 by omega] at loss
  let v := n-1-k
  let d := boxCount (v-2) (k-3) [k-1]
  have val : (coversOf V (k-1) M).card+d=(coversOf V (k-1) c.core).card := by
    have h := card_sdiff_add_card_eq_card (coversOf_antitone (V := V) (r := k-1) (subset_insert A c.core))
    rw [show (coversOf V (k-1) c.core \ coversOf V (k-1) (insert A c.core)).card=_ from loss] at h
    dsimp [d]; rw [box_single _ _ _ (by dsimp [v]; omega),show v-2-(k-1)=v-(k-1)-2 by omega]
    change (coversOf V (k-1) M).card+((v-2).choose (k-3)-(v-(k-1)-2).choose (k-3))=_
    change (v-2).choose (k-3)-(v-(k-1)-2).choose (k-3)+(coversOf V (k-1) M).card=_ at h
    omega
  have cf := card_star univ c.center (k-1) M (fun E h => (subset_erase.mp (sub E h)).2)
  change F.card=M.card+(coversOf V (k-1) M).card at cf
  rw [seven] at cf
  have cc : c.family.card=6+(coversOf V (k-1) c.core).card := by
    rw [Config.family,card_star _ _ _ _ (fun _ => c.outside_core),c.card_core]
  have upper : d ≤ referenceTail v k := by
    have h := box_mono_ground (show v-2 ≤ v-1 by omega) (k-3) [k-1]
    rw [box_single (v-1) (k-3) (k-1) (by dsimp [v]; omega),show v-1-(k-1)=v-k by omega] at h
    exact h
  refine ⟨F,?_,intersecting_star intM,?_,?_,?_,?_⟩
  · have h := sized_star (x := c.center) (V := univ) (r := k-1) (G := M) (by rwa [r])
    change (F : Set (Finset (Fin n))).Sized (k-1+1) at h; rwa [r] at h
  · exact coverAtLeast_star sub (fun E h => by rw [rank h]; omega) (by omega)
      (by simp only [card_univ,Fintype.card_fin]; omega) covM
  · intro h
    obtain ⟨z,hz⟩ := centre_of_contained_copy c h
    by_cases same : z=c.center
    · rw [same,show away F c.center=M from away_star _ _ _ _ (fun E h => (subset_erase.mp (sub E h)).2),seven] at hz
      omega
    have pick (B : Block (Fin n)) : ∃ a ∈ B.pts, a ≠ z := by
      by_cases h : B.p=z
      · exact ⟨B.q,B.hq,h ▸ Ne.symm B.ne⟩
      · exact ⟨B.p,B.hp,h⟩
    obtain ⟨u,ux,uz⟩ := pick c.X
    obtain ⟨w,wy,wz⟩ := pick c.Y
    obtain ⟨j,jz,jne⟩ := pick c.Z
    let D : Finset (Fin n) := {u,w,j}
    have dsz : D.card=3 := card_triple_eq_three_iff.mpr
      ⟨fun h => disjoint_left.mp c.xy ux (h ▸ wy),fun h => disjoint_left.mp c.zx.symm ux (h ▸ jz),
       fun h => disjoint_left.mp c.yz wy (h ▸ jz)⟩
    have dh : Covers M D := by
      rw [show M=insert A c.core from rfl,covers_insert_edge]
      refine ⟨⟨u,by simp [D],mem_insert_of_mem ux⟩,?_⟩
      simp only [Config.core,Config.covers_union,Config.covers_edges]
      exact ⟨⟨Or.inl ⟨u,by simp [D],ux⟩,Or.inl ⟨w,by simp [D],wy⟩⟩,Or.inl ⟨j,by simp [D],jz⟩⟩
    have nox : c.center ∉ D := by
      have h₁ := (mem_erase.mp (vx ux)).1; have h₂ := (mem_erase.mp (vy wy)).1; have h₃ := (mem_erase.mp (vz jz)).1
      simp [D,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃]
    have off := extensions_away (k := k) c.center z same M D dsz dh nox (by simp [D,Ne.symm uz,Ne.symm wz,Ne.symm jne]) (by omega)
    have price := Nat.choose_le_choose (k-4) (by omega : k-2 ≤ n-5)
    rw [Nat.choose_symm_of_eq_add (n := k-2) (a := k-4) (b := 2) (by omega)] at price
    have low := Nat.choose_le_choose 2 (by omega : 6 ≤ k-2)
    change 15 ≤ _ at low
    change _ ≤ (away F z).card at off; omega
  · change F.card+d=c.family.card+1; omega
  · change c.family.card < F.card+referenceTail v k; omega

end Tau4Covering
