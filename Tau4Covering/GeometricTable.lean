module

public import Tau4Covering.GeometricBox
public import Tau4Covering.LongCounts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The finite and infinite-width interpretations of the table following Lemma 7.1 -/

@[expose] public section

namespace Tau4Covering
open Finset

private theorem wide_single {v m r : ℕ} (size : 2≤r) (full : v≤m) : boxCount v r [m]=v.choose r := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le full
  have ref := box_single v r v (le_refl _)
  rw [Nat.sub_self,Nat.choose_eq_zero_of_lt (by omega : 0<r),Nat.sub_zero] at ref
  rw [← ref]
  obtain ⟨t,rt⟩ := Nat.exists_eq_add_of_le (by omega : 1≤r)
  rw [show r=t+1 by omega,box_succ,box_succ,sum_range_add]
  have z : ∑ i ∈ range d,boxCount (v-(v+i+1)) t []=0 := by
    apply sum_eq_zero; intro i _; rw [box_nil,show v-(v+i+1)=0 by omega,Nat.choose_eq_zero_of_lt (by omega)]
  rw [z,Nat.add_zero]

/-- A final coordinate extending past the available ground is a free coordinate,
provided the residual rank is at least two. -/
theorem wide_last_coordinate {v q m : ℕ} (pos : 2≤q) (full : v≤m) (ws : List ℕ) :
    boxCount v (q+ws.length) (ws++[m])=boxCount v (q+ws.length) ws := by
  induction ws generalizing v with
  | nil => simpa [box_nil] using wide_single pos full
  | cons w ws ih =>
    simp only [List.cons_append,List.length_cons]
    exact sum_congr rfl (fun i _ => ih ((Nat.sub_le v (i+1)).trans full))

/-- The lower estimate directly for finite transversal boxes. -/
theorem count_geometric_lower {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) (W : ℤ)
    (ws : List ℕ) (arity : ws.length≤3) (width : ws.sum≤2*k)
    (lo : -12≤(ws.length:ℤ)-(W-v)) (hi : (ws.length:ℤ)-(W-v)≤10) :
    let t := k-4
    let ρ := binRatio v t
    ((k:ℚ)-13)*(ρ^((ws.length:ℤ)-(W-v))*(ws.map (geometricSum ρ)).prod*(v.choose t:ℚ)) ≤
      k*(boxCount W.toNat (t+ws.length) ws:ℚ) := by
  have h := geometric_box_lower hk hv W ws arity width lo hi
  dsimp only at h
  rw [mass_factor,geometricBox_eq_count (by omega : 0<k-4)] at h; exact h

theorem count_geometric_upper {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) (W : ℤ) (ws : List ℕ) :
    let t := k-4
    let ρ := binRatio v t
    (boxCount W.toNat (t+ws.length) ws:ℚ) ≤
      ρ^((ws.length:ℤ)-(W-v))*(ws.map (geometricSum ρ)).prod*(v.choose t:ℚ) := by
  have h := geometric_box_upper hk hv W (ws.map some)
  simp only [boxWidths,List.map_map,Function.comp_def,Option.getD_some,
    geometricProduct,Option.elim_some,List.length_map] at h
  rw [geometricBox_eq_count (by omega : 0<k-4)] at h; simpa using h

/-- The seventh row: two specified blocks at rank k−1 use a third infinite
coordinate and consequently carry the factor 1/(1−ρ). -/
theorem two_blocks_free_coordinate {k v : ℕ} (hk : 1000≤k) (hv : 11*k-1≤v) (c p q : ℕ) :
    let t := k-4
    let ρ := binRatio v t
    (boxCount (v+c) (k-1) [p,q]:ℚ) ≤
      ρ^((3:ℤ)-c)*geometricSum ρ p*geometricSum ρ q*(v.choose t:ℚ)/(1-ρ) := by
  let W := v+c
  let t := k-4
  let ρ := binRatio v t
  have h := geometric_box_upper hk hv (W:ℤ) [some p,some q,none]
  simp only [boxWidths,List.map_cons,List.map_nil,Option.getD_some,Option.getD_none,Int.toNat_natCast,
    geometricProduct,List.prod_cons,List.prod_nil,mul_one,Option.elim_some,Option.elim_none,List.length_cons,
    List.length_nil,Nat.reduceAdd] at h
  have eq := geometricBox_eq_count (by dsimp [t]; omega : 0<t) (W:ℤ) [p,q,W+1]
  simp only [Int.toNat_natCast,List.length_cons,List.length_nil,Nat.reduceAdd,show t+3=k-1 by dsimp [t]; omega] at eq
  have free := wide_last_coordinate (q := k-3) (by omega) (by omega : W≤W+1) [p,q]
  change boxCount W (k-3+2) [p,q,W+1]=boxCount W (k-3+2) [p,q] at free
  rw [show k-3+2=k-1 by omega] at free; rw [free] at eq
  simp only [Nat.cast_ofNat] at h
  rw [eq,show (3:ℤ)-((W:ℤ)-v)=3-c by dsimp [W]; omega] at h
  exact h.trans_eq (by ring)

/-- The reference tail and the first lower-layer step of the table. -/
theorem table_reference_steps {k v : ℕ} (hk : 5≤k) (hv : k≤v) :
    let t := k-4
    referenceTail v k=boxCount (v-1) (k-3) [k-1] ∧
    ((v-1).choose t:ℚ)=binRatio v t*(v.choose t:ℚ) := by
  let t := k-4
  have h := box_single (v-1) (k-3) (k-1) (by omega)
  rw [show v-1-(k-1)=v-k by omega] at h
  refine ⟨h.symm,?_⟩
  have id := Nat.choose_mul_succ_eq (v-1) t
  rw [show v-1+1=v by omega] at id
  have e : ((v-1).choose t:ℚ)*v=(v.choose t:ℚ)*((v:ℚ)-t) := by
    rw [← Nat.cast_sub (by dsimp [t]; omega : t≤v)]; exact_mod_cast id
  change ((v-1).choose t:ℚ)=(((v:ℚ)-t)/v)*(v.choose t:ℚ)
  rw [div_mul_eq_mul_div]; apply (eq_div_iff (by exact_mod_cast (show v≠0 by omega) : (v:ℚ)≠0)).mpr
  linarith only [e]

end Tau4Covering
