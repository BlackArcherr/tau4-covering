module

public import Tau4Covering.ColexCore
public import Tau4Covering.LinearBounds
import Mathlib.Tactic.Ring

/-! # A direct small-core proof for the linear range

The maximum-degree point and the Erdős–Ko–Rado bound give an average upper
bound on the core. Kruskal–Katona then allows its transversal deficit to be
estimated on an initial segment. The two cases of the shadow estimate give
contradictions by different binomial comparisons. -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private theorem top_case_impossible {n d r m full loss X : ℕ}
    (hn : 0 < n) (hr : r < d) (hd : d ≤ 3*(d-r))
    (havg : n*m ≤ (n-1)*full) (hgap : (12*n)*X < full)
    (hbudget : loss ≤ m+4*X) (htop : r*m+(d-r)*full ≤ d*loss) : False := by
  have hh := htop.trans (Nat.mul_le_mul_left d hbudget)
  rw [Nat.mul_add] at hh
  have hdm := Nat.add_mul (d-r) r m
  rw [show d-r+r = d by omega] at hdm
  have hex : (d-r)*(full-m) ≤ d*(4*X) := by
    rw [Nat.mul_sub]; omega
  have hb : full-m ≤ 12*X := by
    apply Nat.le_of_mul_le_mul_left (c := d-r) _ (by omega)
    calc
      _ ≤ _ := hex
      _ ≤ (3*(d-r))*(4*X) := Nat.mul_le_mul_right _ hd
      _ = _ := by ring
  have ha := Nat.add_mul (n-1) 1 full
  rw [show n-1+1 = n by omega, Nat.one_mul] at ha
  have : full ≤ n*(full-m) := by rw [Nat.mul_sub]; omega
  have hh := this.trans (Nat.mul_le_mul_left n hb)
  rw [show n*(12*X) = 12*n*X by ac_rfl] at hh
  omega

/-- B.2(i) without the external diversity theorem. The bound holds without a
covering-number hypothesis on the competing intersecting family. -/
theorem linear_near_small_core {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (hb : 2500*c.family.card ≤ 2500*F.card + (n-1-k).choose (k-1)) :
    ∃ x, (away F x).card < (n-k+13).choose 14 := by
  obtain ⟨x,havg⟩ := exists_core_average (by omega : 0 < n) (by omega : k ≤ n/2) F hs hi
  refine ⟨x,?_⟩
  let V := (univ : Finset (Fin n)).erase x
  let G := away F x
  let L := G.image (V \ ·)
  let d := n-1-k
  let r := k-1
  let a := n-k+13
  let X := (n-k).choose r
  let full := (n-2).choose r
  have hv : V.card = n-1 := by simp [V,card_erase_of_mem]
  have hGV {E} (he : E ∈ G) : E ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp he).2⟩
  have hGc {E} (he : E ∈ G) : E.card = k := hs (mem_away.mp he).1
  have hL : L.card = G.card := by
    apply card_image_of_injOn
    intro A ha B hb h
    simpa only [Finset.sdiff_sdiff_eq_self (hGV ha), Finset.sdiff_sdiff_eq_self (hGV hb)] using congrArg (V \ ·) h
  have hsize : (L : Set (Finset (Fin n))).Sized d := by
    intro D hD
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hD
    rw [card_sdiff_of_subset (hGV ha), hv, hGc ha]
  have hds : d+r = n-2 := by dsimp [d,r]; omega
  have hfull : (d+r).choose d = full := by rw [Nat.choose_symm_add, hds]
  have hprod := Nat.choose_mul_succ_eq (n-2) r
  rw [show n-2+1 = n-1 by omega, show n-1-r = n-k by dsimp [r]; omega] at hprod
  have hav : n*G.card ≤ (n-1)*full := by
    change n*G.card ≤ (n-k)*(n-1).choose r at havg
    rw [Nat.mul_comm (n-k), ← hprod, Nat.mul_comm ((n-2).choose r)] at havg
    exact havg
  have hle : G.card ≤ full := Nat.le_of_mul_le_mul_left
    (hav.trans (Nat.mul_le_mul_right _ (show n-1 ≤ n by omega))) (by omega)
  have he : a.choose d = a.choose 14 := Nat.choose_symm_of_eq_add (by dsimp [a,d]; omega)
  by_contra! hlarge
  obtain low | high := colex_shadow_cases (n := n) (d := d) (r := r) (a := a)
    (by dsimp [r]; omega) (by dsimp [r,d]; omega) (by dsimp [a,d]; omega)
    (by dsimp [a,d,r]; omega) (by omega) L hsize (by rwa [hL,he]) (by rwa [hL,hfull])
  all_goals
    have hshadow : lowerLayer r L = misses V r G := (misses_eq_lowerLayer ..).symm
    have htotal := covers_add_misses V r G
    rw [hv] at htotal
    have hsub := subset_star_away (x := x) (V := univ) (r := r)
      (fun _ _ => subset_univ _) (show (F : Set (Finset (Fin n))).Sized (r+1) by
        rwa [show r+1 = k by dsimp [r]; omega]) hi
    have hsizeF := card_le_card hsub
    rw [card_star _ _ _ _ (fun _ ha => (mem_away.mp ha).2)] at hsizeF
    change F.card ≤ G.card + (coversOf V r G).card at hsizeF
    have hstar := c.lower_bound_three_blocks (by omega)
    change 6+(n-1).choose r ≤ c.family.card + 3*X at hstar
    have scale := Nat.choose_le_choose r (show n-1-k ≤ n-k by omega)
    change 2500*c.family.card ≤ 2500*F.card + (n-1-k).choose r at hb
    change (n-1-k).choose r ≤ X at scale
    have budget : 2500*(misses V r G).card ≤ 2500*G.card+7501*X := by omega
  · rw [hL,he,hshadow] at low
    have hg := linear_shadow_margin hk hn hmax
    change 7501*X+2500*a.choose 14 < 2500*a.choose r at hg
    omega
  · rw [hL,hfull,hshadow] at high
    exact top_case_impossible (by omega : 0 < n) (by dsimp [r,d]; omega)
      (by dsimp [r,d]; omega) hav (linear_top_margin hk hn hmax)
      (by change (misses V r G).card ≤ G.card+4*X; omega) high

theorem linear_small_core_direct {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (hb : c.family.card ≤ F.card) :
    ∃ x, (away F x).card < (n-k+13).choose 14 :=
  linear_near_small_core hk hn hmax c F hs hi (by omega)

end Tau4Covering
