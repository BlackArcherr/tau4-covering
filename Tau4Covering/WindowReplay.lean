module

public import Tau4Covering.PolynomialReduce
public import Tau4Covering.WindowPolynomials
public import Tau4Covering.SmallRankLinear

/-! # Replaying a list of rank-specific covering certificates -/

@[expose] public section

namespace Tau4Covering.WindowPoly
open Finset Newton

/-- Left endpoint in v=n−1−k, integer interval width (none is unbounded),
diversity rank (none selects peeling), and the choices of petal tail bounds. -/
structure Cell where
  start : ℕ
  width : Option ℕ
  cut : Option ℕ
  mask : ℕ
  deriving Inhabited, Repr, DecidableEq

def validCut (k : ℕ) (c : Cell) : Bool :=
  match c.cut with
  | none => decide (2*k^2 ≤ c.start+k+1)
  | some s => decide (s≤k-3)

def checkCell (k : ℕ) (c : Cell) : Bool :=
  decide (3*k ≤ c.start) && validCut k c &&
    (checks k c.mask c.cut).all (fun p => checkPolynomial p (k-1) (c.start-3*k) c.width)

def checkChain (k : ℕ) : ℕ → List Cell → Bool
  | _,[] => false
  | expected,c::cs =>
    decide (c.start=expected) && checkCell k c &&
      match c.width with
      | none => cs.isEmpty
      | some h => checkChain k (expected+h+1) cs

theorem cell_sound {k n : ℕ} (hk : 100≤k) (c : Cell) (valid : checkCell k c=true)
    (lo : c.start+k+1≤n) (hi : ∀ h, c.width=some h → n≤c.start+k+1+h)
    (config : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) (great : config.family.card≤F.card) :
    IsCopy F config.family := by
  obtain ⟨left,tests⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨room,cut⟩ := Bool.and_eq_true_iff.mp left
  have room := of_decide_eq_true room
  let x := n-1-4*k
  have eq : n=x+4*k+1 := by dsimp [x]; omega
  apply extremal_at hk eq c.mask c.cut _ _ config F sz inter cov great
  · cases h : c.cut with
    | none =>
      simp only [validCut,h,decide_eq_true_eq] at cut
      omega
    | some s =>
      simpa only [validCut,h,decide_eq_true_eq] using cut
  · intro p hp
    have chk := List.all_eq_true.mp tests p hp
    apply checkPolynomial_sound p (k-1) _ c.width chk x (by dsimp [x]; omega)
    intro l hl; have h := hi l hl; dsimp [x]; omega

theorem chain_sound {k n : ℕ} (hk : 100≤k) (cs : List Cell) (start : ℕ) (valid : checkChain k start cs=true)
    (lo : start+k+1≤n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) (great : c.family.card≤F.card) :
    IsCopy F c.family := by
  induction cs generalizing start with
  | nil => simp [checkChain] at valid
  | cons hd tl ih =>
    obtain ⟨h,rest⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl := of_decide_eq_true eq
    cases w : hd.width with
    | none => exact cell_sound hk hd ok lo (by simp [w]) c F sz inter cov great
    | some d =>
      by_cases last : n≤hd.start+k+1+d
      · exact cell_sound hk hd ok lo (by intro h he; rw [w] at he; obtain rfl := Option.some.inj he; exact last) c F sz inter cov great
      · simp only [w] at rest
        exact ih _ rest (by omega)

/-- Once the cell booleans for a rank have been proved, combining the two
ground ranges yields extremality and uniqueness for every n≥3k−2. -/
theorem rank_extremal_from_cells {n k : ℕ} (hk : 100≤k) (hn : 3*k-2≤n) (cs : List Cell)
    (ok : checkChain k (47*k/10-k) cs=true)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) :
    F.card≤c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) := by
  by_cases small : 10*n≤47*k
  · exact small_rank_linear_extremal hk hn small c F sz inter cov
  by_cases big : c.family.card≤F.card
  · have copy := chain_sound hk cs _ ok (by omega) c F sz inter cov big
    exact ⟨copy.card_eq.le,fun _ => copy,IsCopy.card_eq⟩
  · exact ⟨by omega,fun he => False.elim (by omega),IsCopy.card_eq⟩

end Tau4Covering.WindowPoly
