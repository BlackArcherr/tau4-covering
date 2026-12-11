module

public import Tau4Covering.BoxPolynomial
public import Tau4Covering.DefectCertificate
public import Tau4Covering.DiversitySharp
public import Tau4Covering.ArchiveCore
import Mathlib.Tactic.Ring

/-! # Exact polynomials in the ambient size for the rank-100 window

Write x=n−1−4k, hence v=x+3k. All top indices in the certificate have the
form x+d with d≥0. Each polynomial below is an integer linear combination
of shifted binomial coefficients. -/

@[expose] public section

namespace Tau4Covering.WindowPoly
open Finset Newton

def point (k : ℕ) := box (3*k) (k-2) [k,k]
def tail (k : ℕ) := minus (bin (3*k-1) (k-3)) (bin (2*k) (k-3))
def layer (k d : ℕ) := bin d (k-4)
def baseBox (k : ℕ) := box (4*k) (k-1) [k-1,k-1,k-1]
def reference (k : ℕ) := combination [(1,baseBox k),(3,tail k),(1,constant 6)]
def gainPoly (k c : ℕ) := box (3*k+c) (k-1) [c-1,k-15,k-15]
def firstCost (k : ℕ) (branch : Bool) : Poly :=
  if branch then scale k (layer k (3*k-2)) else bin (3*k-1) (k-3)
def partCost (k c : ℕ) (branch : Bool) : Poly :=
  if branch then scale (c^2*k : ℕ) (layer k (3*k+c-3)) else box (3*k+c) (k-1) [c,c]
def positiveScore (k c : ℕ) (branch : Bool) :=
  combination [(2,gainPoly k c),(-2,partCost k c branch),(2,tail k),(-1,point k)]
def largeScore (k c : ℕ) (branch : Bool) :=
  combination [(3,gainPoly k c),(-3,partCost k c branch),(4,tail k),(-3,point k)]
def structuralBudget (k : ℕ) := combination [(1,point k),(1,box (3*k) (k-2) [k-1,k-1]),
  (1,box (3*k) (k-2) [k,k-1]),(-3,tail k)]
def pOne (k : ℕ) := box (3*k) (k-1) [k-6,6,k]
def pTwo (k : ℕ) := prefixBox (3*k-5) (k-2) k (k-5)
def pSix (k : ℕ) := ((List.range 6).map (fun i => box (3*k-(i+1)) (k-2) [k-10,k-10])).flatten

def coreSize (k : ℕ) : Option ℕ → Poly
  | none => scale 1264200 (bin (4*k-6) (k-7))
  | some s => bin (3*k+s) s

def coreCut (k : ℕ) : Option ℕ → Poly
  | some s => combination [(1,reference k),(-1,bin (4*k) (k-1)),(1,bin (3*k+s) (k-1)),
      (-1,coreSize k (some s)),(-1,constant 1)]
  | none => combination [(1,reference k),(-((7*k^2+343*k+2401:ℕ):ℤ),bin (4*k-3) (k-4)),
      (-16807,bin (4*k-4) (k-5)),(-117649,bin (4*k-5) (k-6)),(-1,coreSize k none),(-1,constant 1)]

def fixedChecks (k mask : ℕ) (cut : Option ℕ) : List Poly :=
  let g := coreSize k cut
  let B := structuralBudget k
  [combination [(3,point k),(-10,tail k)], combination [(10,tail k),(-27,layer k (3*k-1))],
   combination [(8,tail k),(-5,firstCost k (mask.testBit 2))], coreCut k cut, minus (layer k (3*k-3)) g,
   combination [(1,tail k),(-30,g)],minus (minus (pOne k) B) g,
   minus (minus (pTwo k) B) g,minus (minus (pSix k) B) g]

def normalBit (c : ℕ) := if c=2 then 3 else 2*c-2

def checks (k mask : ℕ) (cut : Option ℕ) : List Poly :=
  fixedChecks k mask cut ++ (List.range 14).flatMap (fun i =>
    let c := i+2
    let ordinary := positiveScore k c (mask.testBit (normalBit c))
    if 3≤c then [ordinary,largeScore k c (mask.testBit (2*c-1))] else [ordinary])

private theorem eval_point (k x : ℕ) : eval (point k) x=(pointLoss (x+3*k) k : ℤ) := by
  unfold point pointLoss; exact eval_box [k,k] (3*k) (k-2) x (by simp; omega)

private theorem eval_tail {k : ℕ} (hk : 100≤k) (x : ℕ) : eval (tail k) x=(referenceTail (x+3*k) k : ℤ) := by
  simp only [tail,eval_minus,eval_bin,referenceTail]
  rw [Nat.cast_sub (Nat.choose_le_choose _ (show x+3*k-k ≤ x+3*k-1 by omega))]
  rw [show x+(3*k-1)=x+3*k-1 by omega,show x+2*k=x+3*k-k by omega]

private theorem eval_gain {k c : ℕ} (hk : 100≤k) (cap : c≤15) (x : ℕ) :
    eval (gainPoly k c) x=(gainAt (x+3*k) k 15 c : ℤ) := by
  unfold gainPoly gainAt; rw [eval_box _ _ _ _ (by simp; omega),Nat.add_assoc]

private theorem eval_part_bound {k c : ℕ} (hk : 100≤k) (lo : 2≤c) (cap : c≤15) (x : ℕ) (branch : Bool) :
    (tailBound (x+3*k) k c : ℤ) ≤ eval (partCost k c branch) x := by
  have n₀ : c≠0 := by omega
  have n₁ : c≠1 := by omega
  cases branch
  · simp only [partCost,Bool.false_eq_true,ite_false,eval_box _ _ _ _ (by simp; omega : [c,c].sum≤3*k+c),
      tailBound,n₀,n₁,ite_false,← Nat.add_assoc]
    exact_mod_cast min_le_left _ _
  · simp only [partCost,ite_true,eval_scale,layer,eval_bin,tailBound,n₀,n₁,ite_false]
    rw [show x+(3*k+c-3)=x+3*k+c-3 by omega]
    exact_mod_cast min_le_right _ _

private theorem one_bound {k : ℕ} (hk : 100≤k) (x : ℕ) (branch : Bool) :
    (tailBound (x+3*k) k 1 : ℤ) ≤ eval (firstCost k branch) x := by
  cases branch
  · simp [tailBound,firstCost,show x+(3*k-1)=x+3*k-1 by omega]
  · simp [tailBound,firstCost,layer,show x+(3*k-2)=x+3*k-2 by omega]

/-- The selected upper bounds on the petal tails imply all alternatives of
the structural defect certificate. -/
theorem defects_of_checks {k : ℕ} (hk : 100 ≤ k) (x mask : ℕ) (cut : Option ℕ) (g : ℕ)
    (all : ∀ p ∈ checks k mask cut, 0≤eval p x) (gBound : (g:ℤ) ≤ eval (coreSize k cut) x) :
    DefectCertificate (x+3*k) k 15 g := by
  let v := x+3*k
  let T := referenceTail v k
  let D := pointLoss v k
  let C := (v-1).choose (k-4)
  let η := tailBound v k
  let Γ := gainAt v k 15
  have fixed (p) (h : p ∈ fixedChecks k mask cut) := all p (List.mem_append_left _ h)
  have f₁ := fixed _ (show combination [(3,point k),(-10,tail k)] ∈ fixedChecks k mask cut by simp [fixedChecks])
  have f₂ := fixed _ (show combination [(10,tail k),(-27,layer k (3*k-1))] ∈ fixedChecks k mask cut by simp [fixedChecks])
  have f₃ := fixed _ (show combination [(8,tail k),(-5,firstCost k (mask.testBit 2))] ∈ fixedChecks k mask cut by simp [fixedChecks])
  have fg := fixed _ (show combination [(1,tail k),(-30,coreSize k cut)] ∈ fixedChecks k mask cut by simp [fixedChecks])
  simp only [eval_comb_cons,eval_comb_nil,eval_point,eval_tail hk,eval_bin,layer,add_zero] at f₁ f₂ f₃ fg
  have one := one_bound hk x (mask.testBit 2)
  change (η 1:ℤ) ≤ _ at one
  change 0 ≤ 8*(T:ℤ)+_ at f₃
  have o : 5*η 1 ≤ 8*T := by omega
  have dt : 10*T≤3*D := by change 0≤3*(D:ℤ)+ -10*(T:ℤ) at f₁; omega
  have ct : 27*C≤10*T := by
    rw [show x+(3*k-1)=v-1 by dsimp [v]; omega] at f₂
    change 0≤10*(T:ℤ)+ -27*(C:ℤ) at f₂; omega
  have gt : 30*g≤T := by change 0≤1*(T:ℤ)+_ at fg; omega
  have scores (c : ℕ) (low : 2≤c) (cap : c≤15) :
      2*η c+D ≤ 2*Γ c+2*T ∧ (3≤c → 3*η c+3*D ≤ 3*Γ c+4*T) := by
    have entry (p) (h : p ∈ (if 3≤c then [positiveScore k c (mask.testBit (normalBit c)),largeScore k c (mask.testBit (2*c-1))]
        else [positiveScore k c (mask.testBit (normalBit c))])) : 0≤eval p x := by
      apply all; apply List.mem_append_right; apply List.mem_flatMap.mpr
      refine ⟨c-2,List.mem_range.mpr (by omega),?_⟩
      simpa only [Nat.sub_add_cancel low] using h
    have first := entry _ (show positiveScore k c (mask.testBit (normalBit c)) ∈ _ by split_ifs <;> simp)
    have h := eval_part_bound hk low cap x (mask.testBit (normalBit c))
    simp only [positiveScore,eval_comb_cons,eval_comb_nil,add_zero,eval_gain hk cap,eval_tail hk,eval_point] at first
    change (η c:ℤ) ≤ _ at h
    change 0 ≤ 2*(Γ c:ℤ)+(_+(2*(T:ℤ)+ -1*(D:ℤ))) at first
    refine ⟨by omega,?_⟩
    intro high
    have second := entry _ (show largeScore k c (mask.testBit (2*c-1)) ∈ _ by simp [high])
    have bnd := eval_part_bound hk low cap x (mask.testBit (2*c-1))
    simp only [largeScore,eval_comb_cons,eval_comb_nil,add_zero,eval_gain hk cap,eval_tail hk,eval_point] at second
    change (η c:ℤ) ≤ _ at bnd
    change 0 ≤ 3*(Γ c:ℤ)+(_+(4*(T:ℤ)+ -3*(D:ℤ))) at second
    omega
  have basic (c : ℕ) (low : 1≤c) (cap : c≤15) : 5*η c ≤ 5*Γ c+8*T := by
    by_cases h : c=1
    · rw [h]; omega
    · have h := (scores c (by omega) cap).1; omega
  have ν : boxCount v (k-2) [k-1,k-1] ≤ D := box_mono_blocks _ _ (.cons (Nat.sub_le k 1) (.cons (Nat.sub_le k 1) .nil))
  have ck : (v-k).choose (k-4) ≤ C := Nat.choose_le_choose _ (by omega)
  constructor
  · intro a b c a1 ab bc c2 cap
    have A := basic a a1 (by omega); have B := basic b (by omega) (by omega); have C' := (scores c c2 cap).1
    change g+η a+η b+η c ≤ Γ a+Γ b+Γ c+3*T; omega
  · intro b c b1 bc cap kind
    change g+boxCount v (k-2) [k-1,k-1]+η b+η c ≤ Γ b+Γ c+3*T
    rcases kind with ⟨rfl,h⟩|h
    · have C' := (scores c (by omega) cap).2 h; omega
    · have B := (scores b h (by omega)).1; have C' := (scores c (by omega) cap).1; omega
  · change g+2*C ≤ T; omega
  · change g+3*C+(v-k).choose (k-4) ≤ 2*T; omega
  · change g+7*C+(v-k).choose (k-4) ≤ 3*T; omega

private theorem eval_base {k : ℕ} (hk : 100≤k) (x : ℕ) :
    eval (baseBox k) x=(boxCount (x+4*k) (k-1) [k-1,k-1,k-1] : ℤ) := by
  apply eval_box; simp; omega

private theorem eval_reference {k n x : ℕ} (hk : 100≤k) (ground : n=x+4*k+1) (c : Config (Fin n) k) :
    eval (reference k) x=(c.family.card : ℤ) := by
  have ref := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
    (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
    (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ref
  rw [show n-1=x+4*k by omega,show x+4*k-k-1=x+3*k-1 by omega,show x+4*k-2*k=x+3*k-k by omega] at ref
  change _=boxCount (x+4*k) (k-1) [k-1,k-1,k-1]+3*referenceTail (x+3*k) k at ref
  rw [Config.family,card_star _ _ _ _ (fun _ => c.outside_core),c.card_core,ref]
  simp only [reference,eval_comb_cons,eval_comb_nil,eval_base hk,eval_tail hk,eval_constant,add_zero]
  push_cast; ring

private theorem eval_budget {k n x : ℕ} (hk : 100≤k) (ground : n=x+4*k+1) (c : Config (Fin n) k) :
    (boxCount (n-1) (k-1) [k,k,k] : ℤ) -
      (coversOf (univ.erase c.center) (k-1) c.core).card = eval (structuralBudget k) x := by
  have exactB := three_block_exact (N := n-1) (by omega : 3≤k)
  have ref := eval_reference hk ground c
  rw [Config.family,card_star _ _ _ _ (fun _ => c.outside_core),c.card_core] at ref
  simp only [structuralBudget,reference,eval_comb_cons,eval_comb_nil,eval_base hk,eval_point,eval_tail hk,eval_constant,add_zero,
    eval_box [k-1,k-1] _ _ x (by simp; omega : [k-1,k-1].sum≤3*k),
    eval_box [k,k-1] _ _ x (by simp; omega : [k,k-1].sum≤3*k)] at ref ⊢
  rw [show n-1=x+4*k by omega,show x+4*k-k=x+3*k by omega] at exactB
  rw [show n-1=x+4*k by omega]
  omega

private theorem eval_q {k : ℕ} (hk : 100≤k) (x : ℕ) :
    eval (pSix k) x = (∑ j ∈ range 6, boxCount (x+3*k-(j+1)) (k-2) [k-10,k-10] : ℕ) := by
  have rule (j : ℕ) (h : j<6) : eval (box (3*k-(j+1)) (k-2) [k-10,k-10]) x =
      (boxCount (x+3*k-(j+1)) (k-2) [k-10,k-10] : ℤ) := by
    rw [eval_box _ _ _ _ (by simp; omega),show x+(3*k-(j+1))=x+3*k-(j+1) by omega]
  change eval (box (3*k-1) (k-2) [k-10,k-10] ++ (box (3*k-2) (k-2) [k-10,k-10] ++
    (box (3*k-3) (k-2) [k-10,k-10] ++ (box (3*k-4) (k-2) [k-10,k-10] ++
    (box (3*k-5) (k-2) [k-10,k-10] ++ (box (3*k-6) (k-2) [k-10,k-10] ++ [])))))) x = _
  simp only [eval_append,show eval [] x=0 from rfl,add_zero]
  have h₀ := rule 0 (by decide); have h₁ := rule 1 (by decide); have h₂ := rule 2 (by decide)
  have h₃ := rule 3 (by decide); have h₄ := rule 4 (by decide); have h₅ := rule 5 (by decide)
  simp only [sum_range_succ,sum_range_zero,Nat.zero_add,Nat.reduceAdd,Nat.cast_add] at *
  omega

/-- A verified cell implies the unconditional extremal theorem at every
ground size in it. The cut is either an integral diversity rank or peeling. -/
theorem extremal_at {k n x : ℕ} (hk : 100≤k) (ground : n=x+4*k+1)
    (mask : ℕ) (cut : Option ℕ)
    (cutRange : match cut with | some s => s≤k-3 | none => 2*k^2≤n)
    (all : ∀ p ∈ checks k mask cut, 0≤eval p x)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) (big : c.family.card≤F.card) :
    IsCopy F c.family := by
  let v := x+3*k
  have nV : n-1-k=v := by dsimp [v]; omega
  have fixed (p) (hp : p ∈ fixedChecks k mask cut) := all p (List.mem_append_left _ hp)
  have cutOK := fixed _ (show coreCut k cut ∈ fixedChecks k mask cut by simp [fixedChecks])
  have core : ∃ y, ((away F y).card : ℤ) ≤ eval (coreSize k cut) x := by
    cases cut with
    | some s =>
      change s≤k-3 at cutRange
      have sym : n-k+s-1=x+(3*k+s) := by omega
      simp only [coreCut,eval_comb_cons,eval_comb_nil,eval_reference hk ground c,eval_constant,eval_bin,add_zero] at cutOK
      by_contra! h
      have d := diversity_aprime (s := s) (by omega) (by omega) cutRange F sz inter (by
        intro j; rw [sym]; have h' := h j
        simp only [coreSize,eval_bin] at h'; omega)
      rw [sym,show n-1=x+4*k by omega] at d
      simp only [coreSize,eval_bin] at cutOK; omega
    | none =>
      rcases archive_core_cases hk cutRange F sz inter cov with ⟨y,h⟩|large
      · refine ⟨y,?_⟩
        simp only [coreSize,eval_scale,eval_bin]
        rw [show n-7=x+(4*k-6) by omega] at h; exact_mod_cast h
      · simp only [coreCut,eval_comb_cons,eval_comb_nil,eval_reference hk ground c,eval_constant,eval_bin,coreSize,eval_scale,add_zero] at cutOK
        rw [show n-4=x+(4*k-3) by omega,show n-5=x+(4*k-4) by omega,
          show n-6=x+(4*k-5) by omega,show n-7=x+(4*k-6) by omega] at large
        have cast := Int.ofNat_le.mpr large
        push_cast at cast cutOK
        have greater := Int.ofNat_le.mpr big
        exfalso; linarith only [greater,cutOK,cast]
  obtain ⟨y,yc⟩ := core
  let g := (away F y).card
  change (g:ℤ) ≤ _ at yc
  have prices := defects_of_checks hk x mask cut g all yc
  change DefectCertificate v k 15 g at prices
  have extra := fixed _ (show minus (layer k (3*k-3)) (coreSize k cut) ∈ fixedChecks k mask cut by simp [fixedChecks])
  simp only [eval_minus,layer,eval_bin] at extra
  rw [show x+(3*k-3)=v-3 by dsimp [v]; omega] at extra
  apply extremal_of_window_certificate (L := 5) (q := 6) (cap := 15) (g := g) (by omega) (by omega)
    (by decide) (by omega) (by decide) (by decide) c F sz inter cov big y le_rfl (by rw [nV]; omega) (nV ▸ prices)
  let ref := (coversOf (univ.erase c.center) (k-1) c.core).card
  let ideal := boxCount (n-1) (k-1) [k,k,k]
  have deficit := eval_budget hk ground c
  change (ideal:ℤ)-ref=eval (structuralBudget k) x at deficit
  have nonneg : ref≤ideal := by
    have capM := c.core_coverAtLeast
    have u := threeBlockBound (univ.erase c.center) k (by simp [card_erase_of_mem]; omega)
    obtain ⟨B,h₁,hd,hB,_,bound⟩ := u
    have cmp := bound c.core (fun _ h => c.core_sized (by omega) h) capM
    have cnt := card_disjoint_blocks (univ.erase c.center) B (k-1) (fun b h => (hB b h).1) hd
    have ranks : B.map Finset.card=[k,k,k] := by
      have e : B.map Finset.card=List.replicate 3 k := List.eq_replicate_iff.mpr
        ⟨by simpa using h₁,by intro z hz; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz; exact (hB b hb).2⟩
      exact e
    rw [ranks,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cnt
    exact cmp.trans_eq cnt
  have lower (P : Poly) (h : minus (minus P (structuralBudget k)) (coreSize k cut) ∈ fixedChecks k mask cut) :
      ((ideal-ref+g:ℕ):ℤ) ≤ eval P x := by
    have ok := fixed _ h
    simp only [eval_minus] at ok; rw [Nat.cast_add,Nat.cast_sub nonneg]; omega
  have p := lower (pOne k) (by simp [fixedChecks])
  have p' := lower (pTwo k) (by simp [fixedChecks])
  have q := lower (pSix k) (by simp [fixedChecks])
  rw [pOne,eval_box _ _ _ _ (by simp; omega)] at p
  rw [pTwo,eval_prefix _ _ _ _ _ (by omega),← Nat.cast_sum,show x+(3*k-5)=v-5 by dsimp [v]; omega] at p'
  rw [eval_q hk] at q
  change ideal-ref+g ≤ boxCount (n-1-k) (k-1) [k-5-1,5+1,k] ∧
    ideal-ref+g ≤ (∑ j ∈ range (k-5),boxCount (n-1-k-5) (k-2) [j+1,k]) ∧
    ideal-ref+g ≤ ∑ j ∈ range 6,boxCount (n-1-k-(j+1)) (k-2) [k-2*5,k-2*5]
  rw [nV]
  rw [show k-5-1=k-6 by omega]; exact ⟨by exact_mod_cast p,by exact_mod_cast p',by exact_mod_cast q⟩

end Tau4Covering.WindowPoly
