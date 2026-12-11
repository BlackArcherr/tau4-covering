module

public import Tau4Covering.OrderedParts
public import Tau4Covering.GraphTail
import Mathlib.Tactic.Ring

/-! # Counting the exceptional (k, k-1, k-2) configuration -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Add one new ground point to the first block. The transversals through
that point need only hit the remaining blocks. -/
theorem box_new_block_point (v r b : ℕ) (ms : List ℕ) :
    boxCount (v+1) (r+1) ((b+1)::ms) = boxCount v (r+1) (b::ms) + boxCount v r ms := by
  rw [box_succ,box_succ,sum_range_succ']
  simp only [Nat.zero_add,Nat.add_sub_cancel]
  congr 1
  apply sum_congr rfl
  intro i _
  congr 1; omega

/-- Exchanging the sizes (k,k-2) for (k-1,k-1) has an exact gain. -/
theorem exceptional_box_exact {N k : ℕ} (hk : 4 ≤ k) (_hn : 3*k ≤ N) :
    boxCount N (k-1) [k,k-1,k-2] + boxCount (N-k) (k-3) [k-1] = boxCount N (k-1) [k-1,k-1,k-1] := by
  let d := k-1
  let b := k-2
  let r := k-3
  let v := N-k
  have hd : d+1=k := by dsimp [d]; omega
  have hb : b+1=d := by dsimp [d,b]; omega
  have hr : r+1=b := by dsimp [r,b]; omega
  have h₁ := box_add_point N b b [d,d]
  have h₂ := box_add_point N b d [d,b]
  rw [hb,show N-b-1=v+1 by dsimp [v,b]; omega] at h₁
  rw [hb,hd,show N-d-1=v by dsimp [v,d]; omega] at h₂
  have e₁ := box_perm (List.perm_middle (a := b) (l₁ := [d,d]) (l₂ := [])) d N
  change boxCount N d [d,d,b]=boxCount N d [b,d,d] at e₁
  have e₂ := box_perm (List.Perm.swap b d []) b v
  have add := box_new_block_point v r b [d]
  rw [hr,hb] at add
  change boxCount N d [k,d,b]+boxCount v r [d]=boxCount N d [d,d,d]
  omega

theorem exceptional_box_gain {N k : ℕ} (hk : 4 ≤ k) (hn : 3*k ≤ N) :
    boxCount N (k-1) [k,k-1,k-2] + referenceTail (N-k) k ≤ boxCount N (k-1) [k-1,k-1,k-1] := by
  have eq := exceptional_box_exact hk hn
  have m := box_mono_ground (Nat.sub_le (N-k) 1) (k-3) [k-1]
  rw [box_single (N-k-1) (k-3) (k-1) (by omega),show N-k-1-(k-1)=N-k-k by omega] at m
  unfold referenceTail; omega

/-- Count uniform supersets of a fixed pair that also meet another block. -/
theorem extensions_hit_bound {W I B : Finset α} {F : Family α} {r : ℕ} (hs : F ⊆ W.powersetCard r)
    (hi : I ⊆ W) (hir : I.card ≤ r) (hd : Disjoint I B)
    (hit : ∀ D ∈ F, ∃ z ∈ D, z ∈ B) :
    (extensions F I).card ≤ boxCount (W.card-I.card) (r-I.card) [B.card] := by
  let Z := B ∩ W
  have sub : extensions F I ⊆ requiredHit W I Z r := by
    intro D hD
    obtain ⟨hF,hI⟩ := mem_extensions.mp hD
    obtain ⟨hDW,hc⟩ := mem_powersetCard.mp (hs hF)
    obtain ⟨z,hz,hB⟩ := hit D hF
    exact mem_requiredHit.mpr ⟨hDW,hc,hI,z,hz,mem_inter.mpr ⟨hB,hDW hz⟩⟩
  have hIZ : I ⊆ W \ Z := fun z hz => mem_sdiff.mpr ⟨hi hz,fun h => disjoint_left.mp hd hz (mem_inter.mp h).1⟩
  have hZW : Z ⊆ W := inter_subset_right
  have hZc := card_le_card (show Z ⊆ W \ I from fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,
    disjoint_left.mp hd.symm (mem_inter.mp hz).1⟩)
  rw [card_sdiff_of_subset hi] at hZc
  have h := card_le_card sub
  rw [card_requiredHit W I Z r hIZ hZW hir,show W.card-Z.card-I.card=W.card-I.card-Z.card by omega,
    ← box_single _ _ _ hZc] at h
  exact h.trans (box_mono_blocks _ _ (.cons (card_le_card inter_subset_left) .nil))

private theorem exceptional_graph (V X Y Z P J : Finset α) (R M : Family α) {k : ℕ}
    (hZ : Z=heart V R) (hne : R.Nonempty) (eq : {X} ∪ petalEdges Y P ∪ R = M)
    (hJ : J ⊆ P) (pair : J.card=2) (sz : Z.card=k-2) (hk : 2 ≤ k)
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (hi : (M : Set (Finset α)).Intersecting) (ht : CoverAtLeast M 3)
    (hs : ∀ E ∈ M, E.card=k) (hV : ∀ E ∈ M, E ⊆ V) :
    PairGraph X Y J (petals Z R) ∧ (∀ E ∈ petals Z R, E.card=2) ∧ P ⊆ X := by
  obtain ⟨h₁,h₂,h₃⟩ := members_of_parts eq
  have hX := h₁ (mem_singleton_self _)
  have he (p) (hp : p ∈ P) : insert p Y ∈ M := h₂ (mem_image_of_mem _ hp)
  have pX : P ⊆ X := by
    intro p hp
    obtain ⟨z,hz,hX⟩ := not_disjoint_iff.mp (hi (he p hp) hX)
    rcases mem_insert.mp hz with rfl | hh
    · exact hX
    · exact False.elim (disjoint_left.mp xy hX hh)
  have hH (E) (h : E ∈ petals Z R) :
      E.card=2 ∧ E.Nonempty ∧ ∃ x ∈ E, x ∈ X := by
    obtain ⟨A,ha,rfl⟩ := mem_image.mp h
    have sub : Z ⊆ A := hZ.symm ▸ heart_subset ha
    have hc : (A \ Z).card=2 := by rw [card_sdiff_of_subset sub,hs _ (h₃ ha),sz]; omega
    obtain ⟨x,hx,hX⟩ := not_disjoint_iff.mp (hi (h₃ ha) hX)
    exact ⟨hc,card_pos.mp (by omega),x,mem_sdiff.mpr ⟨hx,disjoint_left.mp zx.symm hX⟩,hX⟩
  refine ⟨⟨xy,hJ.trans pX,pair,?_,?_,?_⟩,fun E h => (hH E h).1,pX⟩
  · intro E hE
    obtain ⟨hc,_,x,hx,hxX⟩ := hH E hE
    by_cases h : ∃ y ∈ E, y ∈ Y
    · obtain ⟨y,hy,hyY⟩ := h
      have hn : x ≠ y := fun e => disjoint_left.mp xy hxX (e ▸ hyY)
      exact Or.inr ⟨x,hxX,y,hyY,(eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [hc,card_pair hn])).symm⟩
    · have hJ' : J ⊆ E := by
        intro p hp
        obtain ⟨A,ha,rfl⟩ := mem_image.mp hE
        obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hi (h₃ ha) (he p (hJ hp)))
        rcases mem_insert.mp hz' with hEq | hY
        · exact mem_sdiff.mpr ⟨hEq ▸ hz,disjoint_left.mp zx.symm (pX (hJ hp))⟩
        · exact False.elim (h ⟨z,mem_sdiff.mpr ⟨hz,disjoint_left.mp yz hY⟩,hY⟩)
      exact Or.inl (eq_of_subset_of_card_le hJ' (by rw [hc,pair])).symm
  · rw [hZ]; exact petals_cover_two V R hne (fun E h => hV _ (h₃ h))
  · intro a ha b hb hit
    have cov : Covers M {a,b} := by
      intro E hE
      rw [← eq] at hE
      rcases mem_union.mp hE with h | h
      · rcases mem_union.mp h with h | h
        · obtain rfl := mem_singleton.mp h; exact ⟨a,by simp,ha⟩
        · obtain ⟨z,_,rfl⟩ := mem_image.mp h; exact ⟨b,by simp,mem_insert_of_mem hb⟩
      · obtain ⟨z,hz,h'⟩ := hit (E \ Z) (mem_image_of_mem _ h)
        exact ⟨z,hz,(mem_sdiff.mp h').1⟩
    have := ht _ cov; have := card_le_two (a := a) (b := b); omega

private theorem pair_extension_price {W I B : Finset α} {F : Family α} {v k : ℕ}
    (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (hw : W.card ≤ v+2) (hs : F ⊆ W.powersetCard (k-1))
    (hI : I ⊆ W) (hc : I.card=2) (dis : Disjoint I B) (size : B.card ≤ k)
    (hit : ∀ D ∈ F, ∃ z ∈ D, z ∈ B) :
    (extensions F I).card ≤ referenceTail v k + (v-1).choose (k-4) := by
  have bound := extensions_hit_bound hs hI (by omega : I.card ≤ k-1) dis hit
  rw [hc,show k-1-2=k-3 by omega] at bound
  have box := (box_mono_ground (show W.card-2 ≤ v by omega) (k-3) [B.card]).trans
    (box_mono_blocks _ _ (List.Forall₂.cons size .nil))
  rw [box_single v (k-3) k (by omega)] at box
  have pas := Nat.choose_succ_succ' (v-1) (k-4)
  rw [show v-1+1=v by omega,show k-4+1=k-3 by omega] at pas
  have m := Nat.choose_le_choose (k-3) (show v-k ≤ v-1 by omega)
  dsimp [referenceTail]; omega

private theorem mixed_tail {W X Y J : Finset α} {F H : Family α} {v k : ℕ}
    (hk : 1000 ≤ k) (hv : 11*k-1 ≤ v) (hw : W.card=v+2) (hs : F ⊆ W.powersetCard (k-1))
    (graph : PairGraph X Y J H) (hne : H.Nonempty) (rank : ∀ E ∈ H, E.card=2)
    (hX : X ⊆ W) (hY : Y ⊆ W) (sx : X.card ≤ k) (sy : Y.card ≤ k)
    (hit : ∀ D ∈ F, Covers H D)
    (hits : ∀ D ∈ F, (∃ z ∈ D, z ∈ X) ∧ ∃ z ∈ D, z ∈ Y) :
    F.card ≤ 2*(referenceTail v k+(v-1).choose (k-4)) + 2*(v-1).choose (k-4) := by
  have hT := reference_tail_eight hk hv
  apply (pair_branch_bounds F H _ _ (by omega) hne graph.cover rank hit graph.at_most_two ?_ ?_).2 (by omega)
  · intro P hp hc
    rcases graph.same_side hp hc with px | py
    · exact pair_extension_price hk hv hw.le hs (px.trans hX) hp (graph.disjoint.mono_left px) sy (fun D hh => (hits D hh).2)
    · exact pair_extension_price hk hv hw.le hs (py.trans hY) hp (graph.disjoint.symm.mono_left py) sx (fun D hh => (hits D hh).1)
  · intro P hp
    by_cases h : P ⊆ W
    · have hh := extensions_binom hs h (by omega : P.card ≤ k-1)
      simpa only [hw,hp,show v+2-3=v-1 by omega,show k-1-3=k-4 by omega] using hh
    · have he : extensions F P=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hD; obtain ⟨hd,hP⟩ := mem_extensions.mp hD
        exact h (hP.trans (mem_powersetCard.mp (hs hd)).1)
      simp [he]

/-- Lemma 6.6 in additive form. The alternatives express the exact\nthree-way minimum of signed losses without truncated subtraction. -/
theorem OrderedParts.exceptional_cases {V : Finset α} {M : Family α} {k cap : ℕ} (p : OrderedParts V M k cap)
    (hk : 4 ≤ k) (hn : 3*k ≤ V.card) (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (hs : ∀ E ∈ M, E.card=k) (hV : ∀ E ∈ M, E ⊆ V)
    (sx : (heart V p.S).card=k) (sy : (heart V p.T).card=k-1) (sz : (heart V p.R).card=k-2) :
    let v := V.card-k
    let T := referenceTail v k
    let C₁ := (v-1).choose (k-4)
    let Ck := (v-k).choose (k-4)
    let ref := boxCount V.card (k-1) [k-1,k-1,k-1]+3*T
    let L := (coversOf V (k-1) M).card
    L+T ≤ ref+2*C₁ ∨ L+2*T ≤ ref+3*C₁+Ck ∨ L+3*T ≤ ref+7*C₁+Ck := by
  let X := heart V p.S; let Y := heart V p.T; let Z := heart V p.R
  let v := V.card-k; let r := k-1
  let C₁ := (v-1).choose (k-4); let T := referenceTail v k
  have hv : 2*k ≤ v := by dsimp [v]; omega
  obtain ⟨sM,tM,rM⟩ := members_of_parts p.cover
  have eqS : p.S={X} := singleton_full_heart p.nonempty.1 (fun E h => hs _ (sM h)) sx
  obtain ⟨P,hP,eqT⟩ := one_defect_petals (V := V) p.nonempty.2.1 (fun E h => hV _ (tM h))
    (fun E h => hs _ (tM h)) (by omega)
  have he : {X} ∪ petalEdges Y P ∪ p.R = M :=
    (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) eqS.symm eqT.symm) rfl).trans p.cover
  obtain ⟨J,hJP,hJ⟩ := exists_subset_card_eq hP
  obtain ⟨graph,rH,pX⟩ := exceptional_graph V X Y Z P J p.R M rfl p.nonempty.2.2 he hJP hJ sz
    (by omega) p.xy p.yz p.zx hi ht hs hV
  let H := petals Z p.R
  have jX : J ⊆ X := hJP.trans pX
  have xM : X ∈ M := sM (by rw [eqS]; simp)
  have yM (q) (hq : q ∈ P) : insert q Y ∈ M := tM (eqT.symm ▸ mem_image_of_mem _ hq)
  let W₂ := V \ Y; let W₃ := V \ Z
  let F₂ := coversOf W₂ r M
  let F₃ := (coversOf W₃ r M).filter (fun D => ∃ a ∈ D, a ∈ Y)
  let full := coversOf V r ({X,Y,Z} : Family α)
  have xV : X ⊆ V := heart_subset_ground ..
  have yV : Y ⊆ V := heart_subset_ground ..
  have zV : Z ⊆ V := heart_subset_ground ..
  have wc₂ : W₂.card=v+1 := by rw [show W₂.card=_ from card_sdiff_of_subset yV,sy]; dsimp [v]; omega
  have wc₃ : W₃.card=v+2 := by rw [show W₃.card=_ from card_sdiff_of_subset zV,sz]; dsimp [v]; omega
  have f₂ : F₂.card ≤ T := by
    have noncov : ¬Covers M J := fun h => by have := ht J h; omega
    unfold Covers at noncov; push Not at noncov
    obtain ⟨E,he,hdis⟩ := noncov
    have jj : J ⊆ W₂ := fun a ha => mem_sdiff.mpr ⟨xV (jX ha),disjoint_left.mp p.xy (jX ha)⟩
    have hitY : (E ∩ Y).Nonempty := by
      obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<J.card)
      obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp (hi he (yM j (hJP hj)))
      exact ⟨z,mem_inter.mpr ⟨hz,(mem_insert.mp hz').resolve_left (fun eq => hdis _ hj (eq ▸ hz))⟩⟩
    let B := E ∩ W₂
    have clipped : B.card ≤ k-1 := by
      have inc : B ⊆ E \ Y := fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).1,(mem_sdiff.mp (mem_inter.mp hz).2).2⟩
      have h := card_le_card inc
      have count := card_sdiff_add_card_inter E Y
      rw [hs E he] at count
      have pos := card_pos.mpr hitY; omega
    have hh := extensions_hit_bound (F := F₂) (W := W₂) (filter_subset ..) jj (by omega : J.card ≤ r)
      ((disjoint_left.mpr hdis).mono_right (inter_subset_left (s₂ := W₂))) (fun D h => by
        obtain ⟨z,hz,he'⟩ := (mem_coversOf.mp h).2.2 E he
        exact ⟨z,hz,mem_inter.mpr ⟨he',(mem_coversOf.mp h).1 hz⟩⟩)
    rw [wc₂,hJ,show v+1-2=v-1 by omega,show r-2=k-3 by dsimp [r]; omega] at hh
    have bound := box_mono_blocks (v-1) (k-3) (List.Forall₂.cons clipped .nil)
    rw [box_single (v-1) (k-3) (k-1) (by omega),show v-1-(k-1)=v-k by omega] at bound
    have cost : (extensions F₂ J).card ≤ T := hh.trans bound
    have incl : F₂ ⊆ extensions F₂ J := by
      intro D hd
      apply mem_extensions.mpr; refine ⟨hd,?_⟩
      intro q hq
      obtain ⟨a,ha,hy⟩ := (mem_coversOf.mp hd).2.2 _ (yM q (hJP hq))
      rcases mem_insert.mp hy with eq | hy
      · exact eq ▸ ha
      · exact False.elim ((mem_sdiff.mp ((mem_coversOf.mp hd).1 ha)).2 hy)
    exact (card_le_card incl).trans cost
  let D₀ := boxCount v (k-3) [k-1]
  let Ck := (v-k).choose (k-4)
  have f₃ : F₃.card ≤ 8*C₁ ∨ F₃.card ≤ D₀+Ck+3*C₁ ∨ F₃.card ≤ D₀+T+2*C₁ := by
    have hsub : F₃ ⊆ W₃.powersetCard r := (filter_subset ..).trans (filter_subset ..)
    have hnon : H.Nonempty := p.nonempty.2.2.image _
    apply graph_tail_cases (v := v) (k := k) hk hv wc₃ graph hnon rH
      (fun z hz => mem_sdiff.mpr ⟨xV hz,disjoint_left.mp p.zx.symm hz⟩)
      (fun z hz => mem_sdiff.mpr ⟨yV hz,disjoint_left.mp p.yz hz⟩) sx sy hsub
    · intro D hd E he
      obtain ⟨A,ha,rfl⟩ := mem_image.mp he
      obtain ⟨hDW,_,hcov⟩ := mem_coversOf.mp (mem_filter.mp hd).1
      obtain ⟨a,had,haa⟩ := hcov A (rM ha)
      exact ⟨a,had,mem_sdiff.mpr ⟨haa,(mem_sdiff.mp (hDW had)).2⟩⟩
    · intro D hd
      exact ⟨(mem_coversOf.mp (mem_filter.mp hd).1).2.2 X xM,(mem_filter.mp hd).2⟩
  have incl : coversOf V r M ⊆ full ∪ F₂ ∪ F₃ := by
    intro D hd
    obtain ⟨hDV,hDc,hcov⟩ := mem_coversOf.mp hd
    have miss {B : Finset α} (h : ¬ ∃ x ∈ D, x ∈ B) : D ∈ coversOf (V \ B) r M :=
      mem_coversOf.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hDV hx,fun hb => h ⟨x,hx,hb⟩⟩,hDc,hcov⟩
    by_cases hY : ∃ x ∈ D, x ∈ Y
    · by_cases hZ : ∃ x ∈ D, x ∈ Z
      · apply mem_union_left; apply mem_union_left
        have hX := hcov _ xM
        exact mem_coversOf.mpr ⟨hDV,hDc,by simp [Covers,hX,hY,hZ]⟩
      · exact mem_union_right _ (mem_filter.mpr ⟨miss hZ,hY⟩)
    · exact mem_union_left _ (mem_union_right _ (miss hY))
  have count := card_disjoint_blocks V [X,Y,Z] r (by simpa using And.intro xV (And.intro yV zV))
    (by simp [X,Y,Z,p.xy,p.yz,p.zx.symm])
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,List.map_cons,List.map_nil] at count
  change full.card=boxCount V.card r [(heart V p.S).card,(heart V p.T).card,(heart V p.R).card] at count
  rw [sx,sy,sz] at count
  have upper := (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have gain := exceptional_box_exact (N := V.card) hk hn
  change boxCount V.card r [k,k-1,k-2]+D₀=boxCount V.card r [k-1,k-1,k-1] at gain
  have delta := reference_tail_step hk hv
  change D₀+Ck=T+C₁ at delta
  change _ ∨ _ ∨ _
  rcases f₃ with h|h|h
  · right; right
    change (coversOf V r M).card+3*T ≤ boxCount V.card r [k-1,k-1,k-1]+3*T+7*C₁+Ck
    omega
  · right; left
    change (coversOf V r M).card+2*T ≤ boxCount V.card r [k-1,k-1,k-1]+3*T+3*C₁+Ck
    omega
  · left
    change (coversOf V r M).card+T ≤ boxCount V.card r [k-1,k-1,k-1]+3*T+2*C₁
    omega

theorem OrderedParts.exceptional_stability_bound {V : Finset α} {M : Family α} {k : ℕ} (p : OrderedParts V M k)
    (hk : 1000 ≤ k) (hn : 12*k-1 ≤ V.card) (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (hs : ∀ E ∈ M, E.card=k) (hV : ∀ E ∈ M, E ⊆ V)
    (sx : (heart V p.S).card=k) (sy : (heart V p.T).card=k-1) (sz : (heart V p.R).card=k-2) :
    let v := V.card-k
    (coversOf V (k-1) M).card + referenceTail v k ≤
      boxCount V.card (k-1) [k-1,k-1,k-1]+3*referenceTail v k+4*(v-1).choose (k-4)+(v-k).choose (k-4) := by
  let v := V.card-k
  have cases := p.exceptional_cases (by omega) (by omega) hi ht hs hV sx sy sz
  dsimp only at cases ⊢
  have floor := reference_tail_eight (v := V.card-k) hk (by omega)
  rcases cases with h|h|h <;> omega

theorem OrderedParts.exceptional_bound {V : Finset α} {M : Family α} {k : ℕ} (p : OrderedParts V M k)
    (hk : 1000 ≤ k) (hn : 12*k-1 ≤ V.card) (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (hs : ∀ E ∈ M, E.card=k) (hV : ∀ E ∈ M, E ⊆ V)
    (sx : (heart V p.S).card=k) (sy : (heart V p.T).card=k-1) (sz : (heart V p.R).card=k-2) :
    let v := V.card-k
    (coversOf V (k-1) M).card + referenceTail v k ≤
      boxCount V.card (k-1) [k-1,k-1,k-1]+3*referenceTail v k+7*(v-1).choose (k-4) := by
  have h := p.exceptional_stability_bound hk hn hi ht hs hV sx sy sz
  dsimp only at h ⊢
  have := Nat.choose_le_choose (k-4) (by omega : V.card-k-k ≤ V.card-k-1)
  omega

end Tau4Covering
