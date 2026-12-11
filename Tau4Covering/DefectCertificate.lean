module

public import Tau4Covering.PartClassification
public import Tau4Covering.ExceptionalCount
public import Tau4Covering.CountingScheme
import Mathlib.Tactic.Ring

/-! # Reduction to the stated numerical inequalities in §6 and the archived upper window -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

def gainAt (v k cap c : ℕ) := boxCount (v+c) (k-1) [c-1,k-cap,k-cap]

/-- Lemma 6.4 in its general form. The other two parts can have any sizes
at least K. -/
theorem grow_part {N k c K : ℕ} (hk : k≤N) (hc : 1≤c) (ck : c≤k) (y z : ℕ) (hy : K≤y) (hz : K≤z) :
    boxCount N (k-1) [k-c,y,z]+boxCount (N-k+c) (k-1) [c-1,K,K] ≤ boxCount N (k-1) [k-1,y,z] := by
  have split := box_split N (k-1) (k-c) (c-1) [y,z]
  rw [show k-c+(c-1)=k-1 by omega,show N-(k-c)=N-k+c by omega] at split
  have mono := box_mono_blocks (N-k+c) (k-1) (List.Forall₂.cons (le_refl (c-1)) (.cons hy (.cons hz .nil)))
  omega

/-- Sufficient inequalities for all ordinary triples and the exceptional triple.
The inequalities use only binomial coefficients and the finite box count. -/
structure DefectCertificate (v k cap g : ℕ) : Prop where
  positiveParts : ∀ a b c, 1 ≤ a → a≤b → b≤c → 2≤c → c≤cap →
    g+tailBound v k a+tailBound v k b+tailBound v k c ≤
      gainAt v k cap a+gainAt v k cap b+gainAt v k cap c+3*referenceTail v k
  oneFull : ∀ b c, 1≤b → b≤c → c≤cap → ((b=1 ∧ 3≤c) ∨ 2≤b) →
    g+boxCount v (k-2) [k-1,k-1]+tailBound v k b+tailBound v k c ≤
      gainAt v k cap b+gainAt v k cap c+3*referenceTail v k
  exceptional₁ : g+2*(v-1).choose (k-4) ≤ referenceTail v k
  exceptional₂ : g+3*(v-1).choose (k-4)+(v-k).choose (k-4) ≤ 2*referenceTail v k
  exceptional₃ : g+7*(v-1).choose (k-4)+(v-k).choose (k-4) ≤ 3*referenceTail v k

private theorem ordinary_certificate {N k cap a b c g : ℕ} (hk : 4≤k) (hn : 3*k ≤ N) (cap₀ : 1≤cap)
    (ck : c≤k) (ab : a≤b) (bc : b≤c) (high : c≤cap) (ordinary : OrdinaryPattern a b c)
    (h : DefectCertificate (N-k) k cap g) :
    boxCount N (k-1) [k-a,k-b,k-c]+tailBound (N-k) k a+tailBound (N-k) k b+tailBound (N-k) k c+g ≤
      boxCount N (k-1) [k-1,k-1,k-1]+3*referenceTail (N-k) k := by
  let v := N-k
  let d := k-1
  let B (x y z : ℕ) := boxCount N d [x,y,z]
  let Γ := gainAt v k cap
  let η := tailBound v k
  let T := referenceTail v k
  change B (k-a) (k-b) (k-c)+η a+η b+η c+g ≤ B d d d+3*T
  have step (i x y : ℕ) (pos : 1≤i) (enough : i≤k) (hx : k-cap≤x) (hy : k-cap≤y) :
      B (k-i) x y+Γ i ≤ B d x y := grow_part (by omega) pos enough x y hx hy
  have p₂ (x i y : ℕ) (pos : 1≤i) (enough : i≤k) (hx : k-cap≤x) (hy : k-cap≤y) :
      B x (k-i) y+Γ i ≤ B x d y := by
    have e₁ : B x (k-i) y=B (k-i) x y := box_perm (List.Perm.swap (k-i) x [y]) _ _
    have e₂ : B x d y=B d x y := box_perm (List.Perm.swap d x [y]) _ _
    rw [e₁,e₂]; exact step i x y pos enough hx hy
  have p₃ (x y i : ℕ) (pos : 1≤i) (enough : i≤k) (hx : k-cap≤x) (hy : k-cap≤y) :
      B x y (k-i)+Γ i ≤ B x y d := by
    have e₁ : B x y (k-i)=B (k-i) x y := box_comm_three ..
    have e₂ : B x y d=B d x y := box_comm_three ..
    rw [e₁,e₂]; exact step i x y pos enough hx hy
  rcases ordinary with good|⟨rfl,special⟩
  · have s₁ := step a (k-b) (k-c) good.1 (by omega) (by omega) (by omega)
    have s₂ := p₂ d b (k-c) (by omega) (by omega) (by dsimp [d]; omega) (by omega)
    have s₃ := p₃ d d c (by omega) (by omega) (by dsimp [d]; omega) (by dsimp [d]; omega)
    have sum := h.positiveParts a b c good.1 ab bc good.2 high
    change g+η a+η b+η c ≤ Γ a+Γ b+Γ c+3*T at sum
    omega
  · have pos : 1≤b := by rcases special with ⟨hb,_⟩|hb <;> omega
    have s₂ := p₂ k b (k-c) pos (by omega) (by omega) (by omega)
    have s₃ := p₃ k d c (by omega) (by omega) (by omega) (by dsimp [d]; omega)
    have grow := box_add_point N (k-2) d [d,d]
    rw [show d+1=k by dsimp [d]; omega,show k-2+1=d by dsimp [d]; omega,show N-d-1=v by dsimp [d,v]; omega] at grow
    change B k d d = B d d d+boxCount v (k-2) [d,d] at grow
    have sum := h.oneFull b c pos bc high special
    change g+boxCount v (k-2) [d,d]+η b+η c ≤ Γ b+Γ c+3*T at sum
    simp only [Nat.sub_zero,show η 0=0 by simp [η,tailBound],Nat.add_zero]
    omega

/-- Comparison with an arbitrary certified charge g. -/
theorem compare_parts_from_certificate {n k cap g : ℕ} (x : Fin n) (M : Family (Fin n)) (hk : 4≤k)
    (hn : 3*k≤n-1) (cp : 1≤cap) (p : OrderedParts (univ.erase x) M k cap)
    (crit : Critical M 3) (rank : (M : Set (Finset (Fin n))).Sized k)
    (inter : (M : Set (Finset (Fin n))).Intersecting) (out : ∀ A ∈ M, x ∉ A)
    (h : DefectCertificate (n-1-k) k cap g) :
    (∃ d : Config (Fin n) k, d.center=x ∧ d.core=M) ∨
    (coversOf (univ.erase x) (k-1) M).card+g ≤ boxCount (n-1) (k-1) [k-1,k-1,k-1]+3*referenceTail (n-1-k) k := by
  let V := (univ : Finset (Fin n)).erase x
  let a := k-(heart V p.S).card; let b := k-(heart V p.T).card; let c := k-(heart V p.R).card
  have sub (A) (ha : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,out A ha⟩
  obtain ⟨sM,tM,rM⟩ := members_of_parts p.cover
  have counts (S : Family (Fin n)) (hS : S ⊆ M) (ne : S.Nonempty) : (heart V S).card≤k := by
    obtain ⟨A,hA⟩ := ne; exact (card_le_card (heart_subset hA)).trans_eq (rank (hS hA))
  have sx : (heart V p.S).card=k-a := by have := counts p.S sM p.nonempty.1; dsimp [a]; omega
  have sy : (heart V p.T).card=k-b := by have := counts p.T tM p.nonempty.2.1; dsimp [b]; omega
  have sz : (heart V p.R).card=k-c := by have := counts p.R rM p.nonempty.2.2; dsimp [c]; omega
  have vc : V.card=n-1 := by simp [V,card_erase_of_mem]
  rcases p.classify x M crit rank inter out (by omega) with copy|special|ordinary
  · exact Or.inl copy
  · right
    change a=0 ∧ b=1 ∧ c=2 at special
    have cases := p.exceptional_cases hk (by change 3*k≤V.card; omega) inter crit.1 (fun _ h => rank h) sub
      (by change (heart V p.S).card=k; omega) (by change (heart V p.T).card=k-1; omega) (by change (heart V p.R).card=k-2; omega)
    dsimp only at cases; rw [vc] at cases
    obtain ⟨_,_,p₁,p₂,p₃⟩ := h
    rcases cases with h|h|h <;> omega
  · right
    have high := p.large.2.2
    change k-cap≤(heart V p.R).card at high
    have bound := ordinary_certificate (N := n-1) hk hn cp (by dsimp [c]; omega : c≤k) p.order.1 p.order.2
      (by dsimp [c]; omega) ordinary h
    have tail := p.general_tail_upper hk (by change 3*k≤V.card; omega) crit.1 (fun _ h => rank h) sub
    change _ ≤ boxCount V.card (k-1) [(heart V p.S).card,(heart V p.T).card,(heart V p.R).card]+
      tailBound (V.card-k) k a+tailBound (V.card-k) k b+tailBound (V.card-k) k c at tail
    rw [vc,sx,sy,sz] at tail
    change boxCount (n-1) (k-1) [k-a,k-b,k-c]+tailBound (n-1-k) k a+tailBound (n-1-k) k b+tailBound (n-1-k) k c+g ≤ _ at bound
    omega

/-- Proposition 6.7 with its original hypotheses N1–N4. -/
theorem six_seven {n k : ℕ} (x : Fin n) (M : Family (Fin n)) (hk : 31≤k)
    (hn : 3*k≤n-1) (p : OrderedParts (univ.erase x) M k) (crit : Critical M 3)
    (rank : (M : Set (Finset (Fin n))).Sized k) (inter : (M : Set (Finset (Fin n))).Intersecting)
    (out : ∀ A ∈ M, x ∉ A) (notCopy : ¬∃ d : Config (Fin n) k, d.center=x ∧ d.core=M)
    (N₁ : 2*tailBound (n-1-k) k 2+pointLoss (n-1-k) k ≤ 2*gain (n-1-k) k 2)
    (N₂ : ∀ c, 3≤c → c≤15 → 4*tailBound (n-1-k) k c+5*pointLoss (n-1-k) k ≤ 4*gain (n-1-k) k c)
    (N₃ : 4*tailBound (n-1-k) k 1 ≤ 4*referenceTail (n-1-k) k+pointLoss (n-1-k) k)
    (N₄ : 3*(n-1-k-1).choose (k-4) ≤ referenceTail (n-1-k) k) :
    (coversOf (univ.erase x) (k-1) M).card+referenceTail (n-1-k) k ≤
      boxCount (n-1) (k-1) [k-1,k-1,k-1]+3*referenceTail (n-1-k) k+2*(n-1-k-1).choose (k-4) := by
  let v := n-1-k
  let D := pointLoss v k
  let C := (v-1).choose (k-4)
  let Ck := (v-k).choose (k-4)
  let T := referenceTail v k
  let η := tailBound v k
  let Γ := gain v k
  change 2*η 2+D ≤ 2*Γ 2 at N₁
  change ∀ c, 3≤c → c≤15 → 4*η c+5*D ≤ 4*Γ c at N₂
  change 4*η 1 ≤ 4*T+D at N₃
  change 3*C≤T at N₄
  have sm : Ck≤C := Nat.choose_le_choose _ (by omega)
  have middle (j : ℕ) (lo : 2≤j) (high : j≤15) : 2*η j+D ≤ 2*Γ j := by
    by_cases h : j=2
    · exact h ▸ N₁
    · have h' := N₂ j (by omega) high; omega
  have base (j : ℕ) (lo : 1≤j) (high : j≤15) : 4*η j ≤ 4*Γ j+4*T+D := by
    by_cases h : j=1
    · rw [h]; omega
    · have h' := middle j (by omega) high; omega
  have ν : boxCount v (k-2) [k-1,k-1] ≤ D := box_mono_blocks _ _ (.cons (Nat.sub_le k 1) (.cons (Nat.sub_le k 1) .nil))
  have cert : DefectCertificate v k 15 (T-2*C) := by
    constructor
    · intro a b c a1 ab bc c2 high
      have l := base a a1 (by omega); have m := base b (by omega) (by omega); have r := middle c c2 high
      change T-2*C+η a+η b+η c ≤ Γ a+Γ b+Γ c+3*T
      omega
    · intro b c b1 bc high kind
      change T-2*C+boxCount v (k-2) [k-1,k-1]+η b+η c ≤ Γ b+Γ c+3*T
      rcases kind with ⟨eq,h⟩|h
      · rw [eq]; have := N₂ c h high; omega
      · have bl := middle b h (by omega); have cl := middle c (by omega) high; omega
    · change T-2*C+2*C ≤ T; omega
    · change T-2*C+3*C+Ck ≤ 2*T; omega
    · change T-2*C+7*C+Ck ≤ 3*T; omega
  have result := (compare_parts_from_certificate x M (by omega) hn (by decide : 1≤15) p crit rank inter out cert).resolve_left notCopy
  change _+(T-2*C) ≤ _ + 3*T at result
  change _+T ≤ _ + 3*T+2*C; omega

/-- Sufficient structural and price tests for the entire upper window. The
budget here is the actual number of edges outside the selected point. -/
theorem extremal_of_window_certificate {n k cap L q g : ℕ} (hk : 7≤k) (hn : 3*k≤n-1)
    (qpos : 0<q) (cut : 3*L+q≤k) (defects : 2*L+q-1 ≤ cap) (cap₀ : 1 ≤ cap)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) (great : c.family.card≤F.card)
    (x : Fin n) (small : (away F x).card≤g) (extra : g < (n-1-k-3).choose (k-4)+6)
    (pricing : DefectCertificate (n-1-k) k cap g)
    (tests :
      let v := n-1-k
      let budget := boxCount (n-1) (k-1) [k,k,k]-(coversOf (univ.erase c.center) (k-1) c.core).card+g
      budget ≤ boxCount v (k-1) [k-L-1,L+1,k] ∧
      budget ≤ ∑ j ∈ range (k-L), boxCount (v-L) (k-2) [j+1,k] ∧
      budget ≤ ∑ j ∈ range q, boxCount (v-(j+1)) (k-2) [k-2*L,k-2*L]) :
    IsCopy F c.family := by
  let V := (univ : Finset (Fin n)).erase x
  let v := n-1-k
  have VC : V.card=n-1 := by simp [V,card_erase_of_mem]
  obtain ⟨M,sub,cr,size,inter,bu⟩ := competitive_critical_core c (by omega) F sz hi cov great x
  have out (E) (h : E ∈ M) : x ∉ E := (mem_away.mp (sub h)).2
  obtain ⟨p₁,p₂,qprice⟩ := tests
  obtain ⟨u⟩ := structural_partition V M (by omega : 2≤k) qpos cut (by omega)
    (fun E h => size h) (fun E h => subset_erase.mpr ⟨subset_univ _,out E h⟩) cr.1
    (B := boxCount (n-1) (k-1) [k,k,k]-(coversOf (univ.erase c.center) (k-1) c.core).card+g)
    (by rw [VC]; change 6+_ ≤ _+(coversOf V (k-1) M).card at bu; omega)
    (by rwa [VC]) (by rwa [VC]) (by rwa [VC])
  obtain ⟨p⟩ := u.ordered
  have weak : k-cap ≤ k-(2*L+q-1) := Nat.sub_le_sub_left defects k
  let p' : OrderedParts V M k cap := ⟨p.S,p.T,p.R,p.cover,p.nonempty,
    ⟨weak.trans p.large.1,weak.trans p.large.2.1,weak.trans p.large.2.2⟩,p.xy,p.yz,p.zx,p.order⟩
  rcases compare_parts_from_certificate x M (by omega) hn cap₀ p' cr size inter out pricing with copy|low
  · obtain ⟨d,hx,he⟩ := copy
    have same := d.isCopy c
    have contains : d.core ⊆ away F d.center := by rwa [hx,he]
    have eq := eq_of_core_contains d (by omega) F sz hi (same.card_eq.trans_le great) contains (by rw [hx]; omega)
    exact eq ▸ same
  · have ref := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
      (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
      (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ref
    rw [show n-1-2*k=v-k by dsimp [v]; omega] at ref
    change _ = _ + 3*referenceTail v k at ref
    change (coversOf V (k-1) M).card+g ≤ _ + 3*referenceTail v k at low
    change 6+_ ≤ _+(coversOf V (k-1) M).card at bu
    omega

end Tau4Covering
