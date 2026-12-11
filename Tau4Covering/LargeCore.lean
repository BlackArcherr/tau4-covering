module

public import Tau4Covering.Loss
public import Tau4Covering.LinearBounds
import Mathlib.Tactic.Ring

/-! # Eliminating critical cores with at least 400 edges in the linear range -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Intersection of two families avoiding prescribed edges (B1). -/
theorem avoiding_inter (V A B : Finset α) (r : ℕ) :
    (V \ A).powersetCard r ∩ (V \ B).powersetCard r = (V \ (A ∪ B)).powersetCard r := by
  ext P
  simp only [mem_inter, mem_powersetCard, subset_iff, mem_sdiff, mem_union]
  grind

/-- Two adjacent FOT edges together cost one full loss plus the loss of
requiring one more specified point (the unnormalised term `(2-q)U`). -/
theorem pair_loss {V : Finset α} (X Y : Block α) {k : ℕ}
    (hk : 2 ≤ k) (s : X.pts.card = k-1) (hx : X.pts ⊆ V) (hy : Y.pts ⊆ V)
    (hd : Disjoint X.pts Y.pts) :
    (misses V (k-1) (Config.edges X Y)).card =
      (V.card-k).choose (k-1) + (V.card-k-1).choose (k-2) := by
  let A := insert Y.p X.pts
  let B := insert Y.q X.pts
  have hp : Y.p ∉ X.pts := fun h => disjoint_left.mp hd h Y.hp
  have hq : Y.q ∉ X.pts := fun h => disjoint_left.mp hd h Y.hq
  have ha : A.card = k := by simp [A, hp, s]; omega
  have hb : B.card = k := by simp [B, hq, s]; omega
  have haV : A ⊆ V := insert_subset (hy Y.hp) hx
  have hbV : B ⊆ V := insert_subset (hy Y.hq) hx
  have he : A ∪ B = insert Y.p B := by ext; simp [A, B]; tauto
  have hnot : Y.p ∉ B := by simp [B, Y.ne, hp]
  have hc : (A ∪ B).card = k+1 := by rw [he, card_insert_of_notMem hnot, hb]
  have hroom := card_le_card (union_subset haV hbV)
  rw [hc] at hroom
  have h := card_union_add_card_inter ((V \ A).powersetCard (k-1)) ((V \ B).powersetCard (k-1))
  rw [avoiding_inter, card_powersetCard, card_powersetCard, card_powersetCard,
    card_sdiff_of_subset (union_subset haV hbV), card_sdiff_of_subset haV,
    card_sdiff_of_subset hbV, ha, hb, hc] at h
  have heq : misses V (k-1) (Config.edges X Y) =
      (V \ A).powersetCard (k-1) ∪ (V \ B).powersetCard (k-1) := by
    simp [misses_eq_biUnion, Config.edges, A, B]
  rw [heq]
  have hpas := Nat.choose_succ_succ' (V.card-k-1) (k-2)
  rw [show V.card-k-1+1 = V.card-k by omega, show k-2+1 = k-1 by omega] at hpas
  rw [show V.card-(k+1) = V.card-k-1 by omega] at h
  omega

/-- Upper half of Lemma B.1 in integer form. -/
theorem Config.misses_upper {n k : ℕ} (c : Config (Fin n) k) (hk : 2 ≤ k) :
    (misses (univ.erase c.center) (k-1) c.core).card ≤
      3*((n-1-k).choose (k-1) + (n-1-k-1).choose (k-2)) := by
  let V := (univ : Finset (Fin n)).erase c.center
  have hv : V.card = n-1 := by simp [V, card_erase_of_mem]
  have sub (S : Finset (Fin n)) (h : c.center ∉ S) : S ⊆ V := subset_erase.mpr ⟨subset_univ _, h⟩
  have hx := sub _ c.outside.1
  have hy := sub _ c.outside.2.1
  have hz := sub _ c.outside.2.2
  have h₁ := pair_loss c.X c.Y hk c.sizes.1 hx hy c.xy
  have h₂ := pair_loss c.Y c.Z hk c.sizes.2.1 hy hz c.yz
  have h₃ := pair_loss c.Z c.X hk c.sizes.2.2 hz hx c.zx
  change (misses V _ _).card ≤ _
  rw [Config.core, misses_union, misses_union]
  exact (card_union_le ..).trans ((Nat.add_le_add_right (card_union_le ..) _).trans
    (by rw [h₁, h₂, h₃, hv]; omega))

private theorem private_ratio {r b : ℕ} (hr : 999 ≤ r) (hmax : b ≤ 11*r+10) :
    6001*b*(b-1) + 6000*r*(b-1) ≤ 800000*r*(r-1) := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 6001 hmax) (show b-1 ≤ 11*r+10 by omega)
  have h2 := Nat.mul_le_mul_left (6000*r) (show b-1 ≤ 11*r+10 by omega)
  apply (Nat.add_le_add h1 h2).trans
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [show 999+s-1 = 998+s by omega]
  ring_nf
  omega

/-- A core with at least 400 edges exceeds the FOT loss by at least the margin
needed in B.2. Both sides are integer counts on the appropriate punctured ground. -/
theorem large_critical_loss {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) (hmax : n ≤ 12*k)
    (c : Config (Fin n) k) (x : Fin n) (M : Family (Fin n))
    (hM : Critical M 3) (hs : (M : Set (Finset (Fin n))).Sized k)
    (hout : ∀ A ∈ M, x ∉ A) (hcount : 400 ≤ M.card) :
    2000*(misses (univ.erase c.center) (k-1) c.core).card + (n-1-k).choose (k-1) ≤
      2000*(misses (univ.erase x) (k-1) M).card := by
  let V := (univ : Finset (Fin n)).erase x
  let b := n-1-k
  let r := k-1
  have hv : V.card = n-1 := by simp [V, card_erase_of_mem]
  have hV : ∀ A ∈ M, A ⊆ V := fun A h => subset_erase.mpr ⟨subset_univ _, hout A h⟩
  have h₀ := c.misses_upper (by omega)
  have hpriv := hM.count_private (r := k-1) hV (fun _ h => hs h) (by omega) (by omega)
  rw [hv] at hpriv
  have h400 := (Nat.mul_le_mul_right ((b-2).choose (r-2)) hcount).trans hpriv
  have hr : 999 ≤ r := by dsimp [r]; omega
  have hb : r ≤ b := by dsimp [r,b]; omega
  have hm : b ≤ 11*r+10 := by dsimp [r,b]; omega
  have rat := private_ratio hr hm
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let H := (b-2).choose (r-2)
  have hW : b*W = U*r := by
    have hh := Nat.add_one_mul_choose_eq (b-1) (r-1)
    rwa [show b-1+1 = b by omega, show r-1+1 = r by omega] at hh
  have hH : (b-1)*H = W*(r-1) := by
    have hh := Nat.add_one_mul_choose_eq (b-2) (r-2)
    rwa [show b-2+1 = b-1 by omega, show r-2+1 = r-1 by omega] at hh
  have hN : 6001*U + 6000*W ≤ 800000*H := by
    apply Nat.le_of_mul_le_mul_right (c := b*(b-1)) _ (by have := Nat.mul_pos (show 0 < b by omega) (show 0 < b-1 by omega); omega)
    calc
      _ = 6001*b*(b-1)*U + 6000*(b-1)*(b*W) := by rw [Nat.add_mul]; ac_rfl
      _ = (6001*b*(b-1)+6000*r*(b-1))*U := by rw [hW, Nat.add_mul]; ac_rfl
      _ ≤ (800000*r*(r-1))*U := Nat.mul_le_mul_right _ rat
      _ = 800000*(b*((b-1)*H)) := by rw [hH]; rw [show b*(W*(r-1)) = (b*W)*(r-1) by ac_rfl, hW]; ac_rfl
      _ = _ := by ac_rfl
  change _ ≤ 3*(U + W) at h₀
  change 400*H ≤ (misses V r M).card at h400
  change 2000*_ + U ≤ 2000*(misses V r M).card
  omega

end Tau4Covering
