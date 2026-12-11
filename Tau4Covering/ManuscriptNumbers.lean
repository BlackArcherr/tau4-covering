module

public import Tau4Covering.GeometricBox
public import Tau4Covering.CountingScheme
public import Tau4Covering.ClusterClassification
public import Tau4Covering.StabilityNumbers
import Mathlib.Tactic.Ring

/-! # The budgets of §§4 and 8 and numerical constants of Appendix Б -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- Lemma 4.2 for any core G satisfying the size comparison. -/
theorem core_budget_general {α} [DecidableEq α] (V V₀ : Finset α) (M G G₀ : Family α) (r : ℕ)
    (sub : M ⊆ G) (big : 6+(coversOf V₀ r G₀).card ≤ G.card+(coversOf V r G).card) :
    6+(coversOf V₀ r G₀).card ≤ G.card+(coversOf V r M).card :=
  big.trans (Nat.add_le_add_left (card_le_card (coversOf_antitone sub)) _)

theorem Config.core_le_ideal {n k : ℕ} (c : Config (Fin n) k) (hk : 1≤k) (room : 3*k ≤ n-1) :
    (coversOf (univ.erase c.center) (k-1) c.core).card ≤ boxCount (n-1) (k-1) [k,k,k] := by
  let V := (univ : Finset (Fin n)).erase c.center
  have v : V.card=n-1 := by simp [V,card_erase_of_mem]
  obtain ⟨B,h₁,hd,hB,_,bound⟩ := threeBlockBound V k (by omega)
  have cmp := bound c.core (fun _ h => c.core_sized hk h) c.core_coverAtLeast
  have cnt := card_disjoint_blocks V B (k-1) (fun b h => (hB b h).1) hd
  have ranks : B.map Finset.card=[k,k,k] := by
    have e : B.map Finset.card=List.replicate 3 k := List.eq_replicate_iff.mpr
      ⟨by simpa using h₁,by intro z hz; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz; exact (hB b hb).2⟩
    exact e
  rw [ranks,v] at cnt; exact cmp.trans_eq cnt

/-- Corollary 8.2. The two budgets are expressed after multiplication by 10
and 20, respectively, so their half- and tenth-layers are exact. -/
theorem budget_eight_two {n k : ℕ} (hk : 1000≤k) (hn : 12*k≤n) (c : Config (Fin n) k) :
    let v := n-1-k
    let t := k-4
    let U := v.choose t
    let E := (v-3).choose t
    let C₁ := (v-1).choose t
    let T := referenceTail v k
    let D := pointLoss v k
    let S := boxCount (n-1) (k-1) [k,k,k]-(coversOf (univ.erase c.center) (k-1) c.core).card
    U<10*E ∧ 31*C₁<5*T ∧ 10*U<11*C₁ ∧ 10*S+U<30*D ∧ 20*S+2*U+10*T<60*D ∧
      (3*(D:ℚ)) ≤ 3*(binRatio v t)^2*(geometricSum (binRatio v t) k)^2*(U:ℚ) := by
  let v := n-1-k; let t := k-4
  let B := boxCount (n-1) (k-1) [k-1,k-1,k-1]
  let I := boxCount (n-1) (k-1) [k,k,k]
  let R := (coversOf (univ.erase c.center) (k-1) c.core).card
  let T := referenceTail v k; let D := pointLoss v k
  let U := v.choose t; let E := (v-3).choose t; let C₁ := (v-1).choose t
  have hv : 11*k-1 ≤ v := by dsimp [v]; omega
  have pos : 0<C₁ := Nat.choose_pos (by dsimp [t]; omega)
  have f₁ := choose_keep_half (a := v) (r := t) (h := 3) (by dsimp [t]; omega) (by dsimp [t]; omega) (by omega) (by dsimp [t]; omega)
  change U ≤ 2*E at f₁
  have ep : 0<E := Nat.choose_pos (by dsimp [t]; omega)
  have tp := (stability_tail_bounds hk hv).1; change 9*C₁≤T at tp
  have id := Nat.choose_mul_succ_eq (v-1) t
  rw [show v-1+1=v by omega] at id; change C₁*v=U*(v-t) at id
  have up : 10*U<11*C₁ := by
    apply Nat.lt_of_mul_lt_mul_right (a := v)
    rw [Nat.mul_assoc 11,id,show 10*U*v=U*(10*v) by ring,show 11*(U*(v-t))=U*(11*(v-t)) by ring]
    exact Nat.mul_lt_mul_of_pos_left (by dsimp [t]; omega) (Nat.choose_pos (by dsimp [t]; omega))
  have floor := c.core_le_ideal (by omega) (by omega)
  change R≤I at floor
  have ideal := three_block_cost (N := n-1) (by omega : 3≤k)
  change I≤B+3*D at ideal
  have ref := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
    (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
    (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ref
  rw [show n-1-2*k=v-k by dsimp [v]; omega] at ref; change R=B+3*T at ref
  change U<10*E ∧ 31*C₁<5*T ∧ 10*U<11*C₁ ∧ 10*(I-R)+U<30*D ∧ 20*(I-R)+2*U+10*T<60*D ∧ _
  refine ⟨by omega,by omega,up,by omega,by omega,?_⟩
  have h := geometric_box_upper hk hv (v:ℤ) [some k,some k]
  simp only [boxWidths,List.map_cons,List.map_nil,Option.getD_some] at h
  have eq := geometricBox_eq_count (by dsimp [t]; omega : 0<t) (v:ℤ) [k,k]
  simp only [Int.toNat_natCast,List.length_cons,List.length_nil,Nat.reduceAdd,show t+2=k-2 by dsimp [t]; omega] at eq
  change geometricBox t (v:ℤ) [k,k]=(D:ℚ) at eq
  change geometricBox t (v:ℤ) [k,k] ≤ _ at h
  rw [eq] at h
  simp only [List.length_cons,List.length_nil,Nat.reduceAdd,Int.sub_self,sub_zero,Nat.cast_ofNat,
    zpow_ofNat,geometricProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Option.elim_some] at h
  change 3*(D:ℚ) ≤ 3*(binRatio v t)^2*(geometricSum (binRatio v t) k)^2*(U:ℚ)
  change (D:ℚ) ≤ (binRatio v t)^2*(geometricSum (binRatio v t) k*geometricSum (binRatio v t) k)*(U:ℚ) at h
  calc
    _ ≤ 3*_ := mul_le_mul_of_nonneg_left h (by decide)
    _ = _ := by ring

/-- The uniform lower bound for ι in Corollary Б.9(a). -/
theorem iota_linear {n k : ℕ} (hk : 1000≤k) (lo : 3*k-2≤n) (hi : n≤12*k) :
    744*(n-1-k).choose (k-1) < 1000000*(n-1-k-3).choose (k-4) := by
  let b := n-1-k
  let U := b.choose (k-1); let W := (b-1).choose (k-2)
  let E := (b-2).choose (k-3); let I := (b-3).choose (k-4)
  have h₁ := Nat.add_one_mul_choose_eq (b-1) (k-2)
  have h₂ := Nat.add_one_mul_choose_eq (b-2) (k-3)
  have h₃ := Nat.add_one_mul_choose_eq (b-3) (k-4)
  rw [show b-1+1=b by dsimp [b]; omega,show k-2+1=k-1 by omega] at h₁
  rw [show b-2+1=b-1 by dsimp [b]; omega,show k-3+1=k-2 by omega] at h₂
  rw [show b-3+1=b-2 by dsimp [b]; omega,show k-4+1=k-3 by omega] at h₃
  change b*W=U*(k-1) at h₁
  change (b-1)*E=W*(k-2) at h₂
  change (b-2)*I=E*(k-3) at h₃
  have bound : (k-3)^3*U ≤ b^3*I := by
    have p₁ : (k-3)*U≤b*W := by rw [h₁,Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    have p₂ : (k-3)*W≤b*E := by
      have m := Nat.mul_le_mul_right E (Nat.sub_le b 1); rw [h₂] at m
      exact (Nat.mul_le_mul_right W (show k-3≤k-2 by omega)).trans (by simpa [Nat.mul_comm] using m)
    have p₃ : (k-3)*E≤b*I := by
      have m := Nat.mul_le_mul_right I (Nat.sub_le b 2); rw [h₃] at m; simpa [Nat.mul_comm] using m
    calc _ = (k-3)^2*((k-3)*U) := by ring
         _ ≤ (k-3)^2*(b*W) := Nat.mul_le_mul_left _ p₁
         _ = (b*(k-3))*((k-3)*W) := by ring
         _ ≤ (b*(k-3))*(b*E) := Nat.mul_le_mul_left _ p₂
         _ = b^2*((k-3)*E) := by ring
         _ ≤ b^2*(b*I) := Nat.mul_le_mul_left _ p₃
         _ = _ := by ring
  have coef : 744*b^3 < 1000000*(k-3)^3 := by
    have m := Nat.pow_le_pow_left (by dsimp [b]; omega : b≤11*k-1) 3
    have high : 744*(11*k-1)^3 < 1000000*(k-3)^3 := by
      obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk; rw [ei,show 1000+i-3=997+i by omega,show 11*(1000+i)-1=10999+11*i by omega]
      ring_nf; omega
    exact (Nat.mul_le_mul_left _ m).trans_lt high
  have pos : 0<U := Nat.choose_pos (by dsimp [b]; omega)
  have left := Nat.mul_lt_mul_of_pos_right coef pos
  have right := Nat.mul_le_mul_left 1000000 bound
  change 744*U < 1000000*I
  apply Nat.lt_of_mul_lt_mul_left (a := b^3)
  calc _ = 744*b^3*U := by ring
       _ < _ := left
       _ = 1000000*((k-3)^3*U) := by ring
       _ ≤ _ := right
       _ = _ := by ring

end Tau4Covering
