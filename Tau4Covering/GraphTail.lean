module

public import Tau4Covering.PairCovers
public import Tau4Covering.ReferenceCount
public import Tau4Covering.BoxComparison
public import Tau4Covering.PeelingTail
public import Tau4Covering.LongCounts

/-! # Exact prices for the exceptional petal graph (Lemma 6.6) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

theorem reference_tail_step {v k : ℕ} (hk : 4 ≤ k) (hv : 2*k ≤ v) :
    boxCount v (k-3) [k-1]+(v-k).choose (k-4) = referenceTail v k+(v-1).choose (k-4) := by
  rw [box_single _ _ _ (by omega),referenceTail]
  have p := Nat.choose_succ_succ' (v-1) (k-4)
  have q := Nat.choose_succ_succ' (v-k) (k-4)
  rw [show v-1+1=v by omega,show k-4+1=k-3 by omega] at p
  rw [show v-k+1=v-(k-1) by omega,show k-4+1=k-3 by omega] at q
  have a := Nat.choose_le_choose (k-3) (by omega : v-k ≤ v-1)
  have b := Nat.choose_le_choose (k-3) (Nat.sub_le v (k-1)); omega

private theorem left_of_intersecting_covers {X Y J : Finset α} {H : Family α} (g : PairGraph X Y J H)
    {P Q : Finset α} (p : P.card=2) (q : Q.card=2) (ne : P≠Q)
    (cp : Covers H P) (cq : Covers H Q) (touch : ¬Disjoint P Q) : P ⊆ X ∧ Q ⊆ X := by
  rcases g.same_side p cp with px|py <;> rcases g.same_side q cq with qx|qy
  · exact ⟨px,qx⟩
  · exact False.elim (touch (g.disjoint.mono px qy))
  · exact False.elim (touch (g.disjoint.symm.mono py qx))
  · have hits : Covers H (P ∩ Q) := by
      intro A hA
      obtain ⟨a,ha,haA⟩ := cp A hA
      obtain ⟨b,hb,hbA⟩ := cq A hA
      rcases g.edges _ hA with rfl|⟨x,hx,y,hy,rfl⟩
      · exact False.elim (disjoint_left.mp g.disjoint (g.exceptional haA) (py ha))
      · have ax : a≠x := fun e => disjoint_left.mp g.disjoint hx (e ▸ py ha)
        have bx : b≠x := fun e => disjoint_left.mp g.disjoint hx (e ▸ qy hb)
        have ay := mem_singleton.mp ((mem_insert.mp haA).resolve_left ax)
        have by' := mem_singleton.mp ((mem_insert.mp hbA).resolve_left bx)
        exact ⟨y,mem_inter.mpr ⟨ay ▸ ha,by' ▸ hb⟩,by simp⟩
    have low := g.cover _ hits
    have hP : P ∩ Q=P := eq_of_subset_of_card_le inter_subset_left (p.le.trans low)
    have hQ : P ∩ Q=Q := eq_of_subset_of_card_le inter_subset_right (q.le.trans low)
    exact False.elim (ne (hP.symm.trans hQ))

/-- The three alternatives for the tail F₃'. They correspond to zero,
one, or two pair covers. -/
theorem graph_tail_cases {W X Y J : Finset α} {H F : Family α} {v k : ℕ}
    (hk : 4 ≤ k) (hv : 2*k ≤ v) (hw : W.card=v+2) (graph : PairGraph X Y J H)
    (hne : H.Nonempty) (rank : ∀ E ∈ H, E.card=2)
    (xW : X ⊆ W) (yW : Y ⊆ W) (sx : X.card=k) (sy : Y.card=k-1)
    (sub : F ⊆ W.powersetCard (k-1)) (hit : ∀ D ∈ F, Covers H D)
    (meets : ∀ D ∈ F, (∃ x ∈ D, x ∈ X) ∧ ∃ x ∈ D, x ∈ Y) :
    let T := referenceTail v k
    let D₀ := boxCount v (k-3) [k-1]
    let C₁ := (v-1).choose (k-4)
    let Ck := (v-k).choose (k-4)
    F.card ≤ 8*C₁ ∨ F.card ≤ D₀+Ck+3*C₁ ∨ F.card ≤ D₀+T+2*C₁ := by
  let T := referenceTail v k
  let D₀ := boxCount v (k-3) [k-1]
  let C₁ := (v-1).choose (k-4)
  let Ck := (v-k).choose (k-4)
  have step := reference_tail_step hk hv
  change D₀+Ck=T+C₁ at step
  have ck : Ck ≤ C₁ := Nat.choose_le_choose _ (by omega)
  let pairF (P K : Finset α) := requiredHit W P K (k-1)
  have inc (P K : Finset α) (meet : ∀ D ∈ F, ∃ x ∈ D, x ∈ K) : extensions F P ⊆ pairF P K := by
    intro D hd; obtain ⟨hF,hP⟩ := mem_extensions.mp hd
    obtain ⟨hW,sz⟩ := mem_powersetCard.mp (sub hF)
    exact mem_requiredHit.mpr ⟨hW,sz,hP,meet D hF⟩
  have leftCount (P : Finset α) (p : P.card=2) (px : P ⊆ X) : (pairF P Y).card=D₀ := by
    have h := card_requiredHit W P Y (k-1)
      (fun z hz => mem_sdiff.mpr ⟨xW (px hz),disjoint_left.mp graph.disjoint (px hz)⟩) yW (by omega)
    rw [hw,p,sy,show v+2-2=v by omega,show v+2-(k-1)-2=v-(k-1) by omega,show k-1-2=k-3 by omega] at h
    change _ = boxCount v (k-3) [k-1]; rw [box_single _ _ _ (by omega)]; exact h
  have cost (P : Finset α) (p : P.card=2) (cov : Covers H P) : (extensions F P).card ≤ D₀+Ck := by
    rcases graph.same_side p cov with px|py
    · have h := (card_le_card (inc P Y (fun D h => (meets D h).2))).trans_eq (leftCount P p px)
      omega
    · have h := card_requiredHit W P X (k-1)
        (fun z hz => mem_sdiff.mpr ⟨yW (py hz),disjoint_left.mp graph.disjoint.symm (py hz)⟩) xW (by omega)
      rw [hw,p,sx,show v+2-2=v by omega,show v+2-k-2=v-k by omega,show k-1-2=k-3 by omega] at h
      have count := (card_le_card (inc P X (fun D h => (meets D h).1))).trans_eq h
      dsimp [D₀,Ck]; rw [box_single _ _ _ (by omega)]
      have s := Nat.choose_succ_succ' (v-k) (k-4)
      rw [show v-k+1=v-(k-1) by omega,show k-4+1=k-3 by omega] at s
      have m := Nat.choose_le_choose (k-3) (Nat.sub_le v (k-1))
      omega
  have triple (P : Finset α) (p : P.card=3) : (extensions F P).card ≤ C₁ := by
    by_cases inW : P ⊆ W
    · have h := extensions_binom sub inW (by omega : P.card ≤ k-1)
      simpa only [hw,p,show v+2-3=v-1 by omega,show k-1-3=k-4 by omega] using h
    · have empty : extensions F P=∅ := eq_empty_iff_forall_notMem.mpr (fun D h =>
        inW ((mem_extensions.mp h).2.trans (mem_powersetCard.mp (sub (mem_extensions.mp h).1)).1))
      simp [empty]
  let S := (W.powersetCard 2).filter (Covers H)
  have test (P : Finset α) (p : P.card=2) (c : Covers H P) : P ∈ S := mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨(graph.same_side p c).elim (fun h => h.trans xW) (fun h => h.trans yW),p⟩,c⟩
  have facts {P : Finset α} (h : P ∈ S) : P.card=2 ∧ Covers H P :=
    ⟨(mem_powersetCard.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have bound := graph.at_most_two S (fun _ h => facts h)
  change F.card ≤ 8*C₁ ∨ F.card ≤ D₀+Ck+3*C₁ ∨ F.card ≤ D₀+T+2*C₁
  rcases Nat.lt_trichotomy S.card 1 with h₀|h₁|h₂
  · left
    have empty := card_eq_zero.mp (by omega : S.card=0)
    have c := pair_branch_cost F H (2*C₁) C₁ le_rfl hne graph.cover rank hit graph.at_most_two
      (fun P p c => False.elim (by have := test P p c; simp [empty] at this)) triple
    omega
  · right; left
    obtain ⟨P,e⟩ := card_eq_one.mp h₁
    obtain ⟨p,cp⟩ := facts (show P ∈ S by simp [e])
    have b := one_pair_cost F H C₁ p cp (fun D d c => mem_singleton.mp (e ▸ test D d c)) graph.cover rank hit triple
    have := cost P p cp; omega
  · right; right
    obtain ⟨P,Q,ne,e⟩ := card_eq_two.mp (by omega : S.card=2)
    obtain ⟨p,cp⟩ := facts (show P ∈ S by simp [e])
    obtain ⟨q,cq⟩ := facts (show Q ∈ S by simp [e])
    have onlyPairs (D) (d : D.card=2) (c : Covers H D) : D=P ∨ D=Q := by have := test D d c; simpa [e] using this
    have price := two_pair_remainder F H C₁ p q ne cp cq onlyPairs graph.cover rank hit triple
    by_cases dis : Disjoint P Q
    · simp only [dis,ite_true,Nat.add_zero] at price
      have union := card_union_le (extensions F P) (extensions F Q)
      have := cost P p cp; have := cost Q q cq; omega
    · simp only [dis,ite_false] at price
      obtain ⟨px,qx⟩ := left_of_intersecting_covers graph p q ne cp cq dis
      have pq : (P ∪ Q).card=3 := by
        have h := card_union_add_card_inter P Q
        have common := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp dis)
        have less : (P ∩ Q).card<2 := by
          by_contra! h
          have hp : P ∩ Q=P := eq_of_subset_of_card_le inter_subset_left (by omega)
          have hq : P ∩ Q=Q := eq_of_subset_of_card_le inter_subset_right (by omega)
          exact ne (hp.symm.trans hq)
        omega
      have eq : pairF P Y ∩ pairF Q Y=pairF (P ∪ Q) Y := by ext D; simp [pairF]; tauto
      have intersect := card_requiredHit W (P ∪ Q) Y (k-1)
        (fun z hz => mem_sdiff.mpr ⟨xW ((union_subset px qx) hz),disjoint_left.mp graph.disjoint ((union_subset px qx) hz)⟩)
        yW (by omega)
      rw [hw,pq,sy,show v+2-3=v-1 by omega,show v+2-(k-1)-3=v-k by omega,show k-1-3=k-4 by omega] at intersect
      have both := card_union_add_card_inter (pairF P Y) (pairF Q Y)
      rw [eq,leftCount P p px,leftCount Q q qx] at both
      change (pairF (P ∪ Q) Y).card=C₁-Ck at intersect
      have sub' := card_le_card (union_subset_union (inc P Y (fun D h => (meets D h).2))
        (inc Q Y (fun D h => (meets D h).2)))
      omega

end Tau4Covering
