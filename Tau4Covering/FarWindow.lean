module

public import Tau4Covering.DefectCertificate
public import Tau4Covering.SmallCore
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! # The unbounded tail of the rank-100 problem -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- At fixed rank, deleting h points loses at most one percent of a binomial
layer if the rank times h is at most one hundredth of the ground size. -/
private theorem keep_percent {a h r : ℕ} (h₀ : 0<r) (room : h+r ≤ a) (cost : 100*(h*r) ≤ a) :
    99*a.choose r ≤ 100*(a-h).choose r := by
  have loss := choose_drop a h r (by omega) h₀
  have eq := Nat.add_one_mul_choose_eq (a-1) (r-1)
  rw [show a-1+1=a by omega,show r-1+1=r by omega] at eq
  have small : 100*(h*(a-1).choose (r-1)) ≤ a.choose r := by
    apply Nat.le_of_mul_le_mul_left (c := a) _ (by omega)
    calc _ = (100*h)*(a*(a-1).choose (r-1)) := by ring
         _ = (100*(h*r))*a.choose r := by rw [eq]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ cost
  omega

theorem box_upper_product (ms : List ℕ) (v t : ℕ) :
    boxCount v (t+ms.length) ms ≤ ms.prod*v.choose t := by
  induction ms generalizing v with
  | nil => simp
  | cons m ms ih =>
    rw [List.length_cons,show t+(ms.length+1)=(t+ms.length)+1 by omega,box_succ]
    have bound (j : ℕ) (_h : j ∈ range m) : boxCount (v-(j+1)) (t+ms.length) ms ≤ ms.prod*v.choose t :=
      (ih _).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose t (Nat.sub_le ..)))
    have hh := sum_le_sum bound
    rw [sum_const_nat (fun _ _ => rfl),card_range] at hh
    simpa [Nat.mul_assoc] using hh

private theorem far_common_layer {n k : ℕ} (hk : 100 ≤ k) (hn : 1000*k^2 ≤ n) :
    99*(n-4).choose (k-4) ≤ 100*(n-1-k-3*k).choose (k-4) := by
  have k₂ := Nat.mul_le_mul_right k hk
  have n₀ : 1000*k ≤ n := by rw [Nat.pow_two] at hn; omega
  have cost : 100*((4*k-3)*(k-4)) ≤ n-4 := by
    have e := Nat.mul_le_mul (Nat.sub_le (4*k) 3) (Nat.sub_le k 4)
    rw [show 4*k*k=4*k^2 by ring] at e; omega
  have keep := keep_percent (a := n-4) (h := 4*k-3) (r := k-4) (by omega) (by omega) cost
  rwa [show n-4-(4*k-3)=n-1-k-3*k by omega] at keep

private theorem far_tail {n k : ℕ} (hk : 100 ≤ k) (hn : 1000*k^2 ≤ n) :
    10*peelingTail n k 7 ≤ (n-4).choose (k-4) := by
  have k₂ := Nat.mul_le_mul_right k hk
  have n₀ : 10000*k ≤ n := by rw [Nat.pow_two] at hn; omega
  have tail := peeling_tail_bound hk (by omega : 2*k^2 ≤ n) (by omega : 7≤k)
  have step (i : ℕ) (low : 4≤i) (high : i≤6) :
      1000*(n-(i+1)).choose (k-(i+1)) ≤ (n-i).choose (k-i) := by
    have id := Nat.add_one_mul_choose_eq (n-(i+1)) (k-(i+1))
    rw [show n-(i+1)+1=n-i by omega,show k-(i+1)+1=k-i by omega] at id
    apply Nat.le_of_mul_le_mul_right (c := k-i) _ (by omega)
    rw [← id,show 1000*(n-(i+1)).choose (k-(i+1))*(k-i)=(1000*(k-i))*(n-(i+1)).choose (k-(i+1)) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have a := step 4 (by decide) (by decide); have b := step 5 (by decide) (by decide); have c := step 6 (by decide) (by decide)
  simp only [Nat.reduceAdd,Nat.reducePow] at a b c tail
  omega

private theorem far_small_core {n k : ℕ} (hk : 100 ≤ k) (hn : 1000*k^2 ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) (great : c.family.card≤F.card) :
    ∃ x, 10*(away F x).card ≤ (n-4).choose (k-4) := by
  obtain ⟨R,intR,rank,counts,single,tail⟩ := peel_to_rank (univ : Finset (Fin n)) F (by decide : 1≤7)
    (by omega) hi (fun A h => mem_powersetCard.mpr ⟨subset_univ _,sz h⟩)
  simp only [card_univ,Fintype.card_fin] at tail
  by_cases some : ∃ x, {x} ∈ R
  · obtain ⟨x,h⟩ := some
    have eq : uncovered F R = away F x := by rw [single x h]; ext; simp [uncovered]
    rw [eq] at tail; exact ⟨x,(Nat.mul_le_mul_left 10 tail).trans (far_tail hk hn)⟩
  · push Not at some
    have up := no_singleton_layers (by omega) F R sz hi cov intR (fun _ h => (rank _ h).2) counts some tail
    let B := (n-4).choose (k-4)
    let L := (n-1-k-3*k).choose (k-4)
    have t := far_tail hk hn
    have kp : 0<k := by omega
    have k₂ := Nat.mul_le_mul_right k hk
    have n₀ : 1000*k ≤ n := by rw [Nat.pow_two] at hn; omega
    have u : 7^2*k^2+7^3*k+7^4+7^5+7^6+1 ≤ 80*k^2 := by obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk; rw [ei]; ring_nf; omega
    have price := Nat.mul_le_mul_right B u
    rw [Nat.add_mul,Nat.one_mul] at price
    change F.card ≤ peelingTail n k 7+_*B at up
    change 10*peelingTail n k 7 ≤ B at t
    have bound : F.card≤80*k^2*B := by omega
    have keep := far_common_layer hk hn
    change 99*B ≤ 100*L at keep
    have lower := c.subblocks_lower (by omega) (k-1) le_rfl
    have mono := Nat.choose_le_choose (k-4) (show n-1-k-3*k ≤ n-1-3*(k-1) by omega)
    have low := (Nat.mul_le_mul_left ((k-1)^3) mono).trans lower
    change (k-1)^3*L ≤ c.family.card at low
    have lpos : 0<L := Nat.choose_pos (by omega)
    have coef : 8000*k^2 < 99*(k-1)^3 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk; rw [show 100+i-1=99+i by omega]; ring_nf; omega
    have mult := Nat.mul_lt_mul_of_pos_right coef lpos
    have upper := Nat.mul_le_mul_left (80*k^2) keep
    rw [show 80*k^2*(99*B)=99*(80*k^2*B) by ring,show 80*k^2*(100*L)=8000*k^2*L by ring] at upper
    rw [show 99*(k-1)^3*L=99*((k-1)^3*L) by ring] at mult
    omega

private theorem far_defects {k n g : ℕ} (hk : 100≤k) (hn : 1000*k^2 ≤ n)
    (small : 10*g ≤ (n-4).choose (k-4)) :
    DefectCertificate (n-1-k) k 15 g := by
  let v := n-1-k
  let B := (n-4).choose (k-4)
  let L := (v-3*k).choose (k-4)
  let D := pointLoss v k
  let T := referenceTail v k
  let C₁ := (v-1).choose (k-4)
  let Ck := (v-k).choose (k-4)
  let η := tailBound v k
  let Γ := gainAt v k 15
  have kk := Nat.mul_le_mul_right k hk
  have n₀ : 1000*k ≤ n := by rw [Nat.pow_two] at hn; omega
  have v₀ : 10*k ≤ v := by dsimp [v]; omega
  have close := far_common_layer hk hn
  change 99*B ≤ 100*L at close
  change 10*g≤B at small
  have cnt (c) (c₂ : 2≤c) (c₁₅ : c≤15) : (c-1)*(k-15)^2*L ≤ Γ c := by
    have h := box_lower_product [c-1,k-15,k-15] (v+c) (k-1) (by simp; omega)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,Nat.reduceAdd,
      List.prod_cons,List.prod_nil,Nat.mul_one] at h
    rw [show k-1-3=k-4 by omega,← Nat.pow_two] at h
    have m := Nat.choose_le_choose (k-4) (by omega : v-3*k ≤ v+c-(c-1+(k-15+(k-15))))
    exact (Nat.mul_le_mul_left _ m).trans h
  have tail (c) (c₂ : 2≤c) (c₁₅ : c≤15) : η c ≤ c^2*k*B := by
    have e : η c ≤ c^2*k*(v+c-3).choose (k-4) := by simp [η,tailBound,show c≠0 by omega,show c≠1 by omega]
    exact e.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by dsimp [v]; omega)))
  have Dcap : D≤k^2*B := by
    have up := box_upper_product [k,k] v (k-4)
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.prod_cons,List.prod_nil,Nat.mul_one,
      show k-4+2=k-2 by omega,← Nat.pow_two] at up
    exact up.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by dsimp [v]; omega)))
  have Tlow : (k-1)*L ≤ T := by
    have h := box_lower_product [k-1] (v-1) (k-3) (by simp; omega)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,Nat.reduceAdd,
      List.prod_cons,List.prod_nil,Nat.mul_one] at h
    rw [show k-3-1=k-4 by omega,box_single _ _ _ (by omega),show v-1-(k-1)=v-k by omega] at h
    exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose (k-4) (by dsimp [v]; omega : v-3*k ≤ v-k))).trans h
  have many := Nat.mul_le_mul_right L (by omega : 99 ≤ k-1)
  have pay : 8*B≤T := by omega
  have e₁ : 4*η 1 ≤ D := by
    have bound : η 1 ≤ k*B := by
      have h : η 1 ≤ k*(v-2).choose (k-4) := by simp [η,tailBound]
      exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by dsimp [v]; omega)))
    have low := box_lower_product [k,k] v (k-2) (by simp; omega)
    simp only [List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil,Nat.reduceAdd,
      List.prod_cons,List.prod_nil,Nat.mul_one,show k-2-2=k-4 by omega,← Nat.pow_two] at low
    have scaled := (Nat.mul_le_mul_left (k^2) (Nat.choose_le_choose (k-4) (by omega : v-3*k ≤ v-(k+k)))).trans low
    change k^2*L ≤ D at scaled
    have a := Nat.mul_le_mul_left k close
    have b := Nat.mul_le_mul_right L (by rw [Nat.pow_two]; omega : 100*k≤k^2)
    rw [show k*(99*B)=99*(k*B) by ring,show k*(100*L)=(100*k)*L by ring] at a
    omega
  have prices (c : ℕ) (lo : 2≤c) (hi : c≤15) :
      2*η c+D ≤ 2*Γ c ∧ (3≤c → 4*η c+5*D ≤ 4*Γ c) := by
    have C := cnt c lo hi
    have E := tail c lo hi
    have coef (p q : ℕ) (bound : 100*(p*(c^2*k)+q*k^2) ≤ 99*(p*((c-1)*(k-15)^2))) :
        p*η c+q*D ≤ p*Γ c := by
      have top := Nat.add_le_add (Nat.mul_le_mul_left p E) (Nat.mul_le_mul_left q Dcap)
      have low := Nat.mul_le_mul_left p C
      have mult := Nat.mul_le_mul_left (p*((c-1)*(k-15)^2)) close
      have cash := Nat.mul_le_mul_right B bound
      rw [show p*(c^2*k*B)+q*(k^2*B)=(p*(c^2*k)+q*k^2)*B by ring] at top
      rw [show p*((c-1)*(k-15)^2*L)=(p*((c-1)*(k-15)^2))*L by ring] at low
      rw [show p*((c-1)*(k-15)^2)*(99*B)=99*((p*((c-1)*(k-15)^2))*B) by ring,
        show p*((c-1)*(k-15)^2)*(100*L)=100*((p*((c-1)*(k-15)^2))*L) by ring] at mult
      rw [Nat.mul_assoc 100,Nat.mul_assoc 99] at cash
      omega
    constructor
    · have h : 2*η c+1*D ≤ 2*Γ c := coef 2 1 (by
        obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk; rw [ei,show 100+i-15=85+i by omega]
        interval_cases c <;> norm_num <;> ring_nf <;> omega)
      simpa using h
    · intro h
      exact coef 4 5 (by
        obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk; rw [ei,show 100+i-15=85+i by omega]
        interval_cases c <;> norm_num <;> ring_nf <;> omega)
  have basic (c : ℕ) (pos : 1≤c) (hi : c≤15) : 4*η c ≤ 4*Γ c+D := by
    by_cases h : c=1
    · rw [h]; omega
    · have := (prices c (by omega) hi).1; omega
  have ν : boxCount v (k-2) [k-1,k-1] ≤ D := box_mono_blocks _ _ (.cons (Nat.sub_le k 1) (.cons (Nat.sub_le k 1) .nil))
  have c₁cap : C₁≤B := Nat.choose_le_choose _ (by dsimp [v]; omega)
  have ckcap : Ck≤B := Nat.choose_le_choose _ (by dsimp [v]; omega)
  constructor
  · intro a b c a1 ab bc c2 high
    have l := basic a a1 (by omega); have middle := basic b (by omega) (by omega); have right := (prices c c2 high).1
    change g+η a+η b+η c ≤ Γ a+Γ b+Γ c+3*T; omega
  · intro b c b1 bc high kind
    change g+boxCount v (k-2) [k-1,k-1]+η b+η c ≤ Γ b+Γ c+3*T
    rcases kind with ⟨eq,h⟩|h
    · rw [eq]; have := (prices c (by omega) high).2 h; omega
    · have bl := (prices b h (by omega)).1; have cl := (prices c (by omega) high).1; omega
  · change g+2*C₁ ≤ T; omega
  · change g+3*C₁+Ck ≤ 2*T; omega
  · change g+7*C₁+Ck ≤ 3*T; omega

/-- An explicit infinite range for every k≥100, including ranks below 1000. -/
theorem small_rank_far_extremal {n k : ℕ} (hk : 100≤k) (hn : 1000*k^2 ≤ n) (c : Config (Fin n) k)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) :
    F.card ≤ c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) := by
  by_cases great : c.family.card≤F.card
  · obtain ⟨x,small⟩ := far_small_core hk hn c F sz hi cov great
    let g := (away F x).card
    let v := n-1-k
    let B := (n-4).choose (k-4)
    let L := (v-3*k).choose (k-4)
    let D := pointLoss v k
    let T := referenceTail v k
    have kk := Nat.mul_le_mul_right k hk
    have n₀ : 1000*k ≤ n := by rw [Nat.pow_two] at hn; omega
    have v₀ : 10*k≤v := by dsimp [v]; omega
    have keep := far_common_layer hk hn
    change 99*B ≤ 100*L at keep
    change 10*g≤B at small
    have pos : 0<L := Nat.choose_pos (by dsimp [v]; omega)
    have hD : D ≤ k^2*B := by
      have hh := box_upper_product [k,k] v (k-4)
      simp only [List.length_cons,List.length_nil,Nat.reduceAdd,List.prod_cons,List.prod_nil,Nat.mul_one,
        show k-4+2=k-2 by omega,← Nat.pow_two] at hh
      exact hh.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by dsimp [v]; omega)))
    have price (w a b z : ℕ) (room : v-3*k ≤ w-(a+b+z)) (coef : 330*k^2 ≤ 99*(a*b*z)) :
        3*D+g ≤ boxCount w (k-1) [a,b,z] := by
      have lb := box_lower_product [a,b,z] w (k-1) (by simp; omega)
      simp only [List.prod_cons,List.prod_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
        Nat.mul_one,Nat.add_zero,Nat.reduceAdd,show k-1-3=k-4 by omega] at lb
      have h := (Nat.mul_le_mul_left (a*(b*z)) (Nat.choose_le_choose (k-4) (by omega : v-3*k≤w-(a+(b+z))))).trans lb
      change (a*(b*z))*L ≤ boxCount w (k-1) [a,b,z] at h
      have up := Nat.mul_le_mul_left (k^2) keep
      have cert := Nat.mul_le_mul_right L coef
      rw [show k^2*(99*B)=99*(k^2*B) by ring,show k^2*(100*L)=100*(k^2*L) by ring] at up
      rw [Nat.mul_assoc 330,show 99*(a*b*z)*L=99*(a*(b*z)*L) by ring] at cert
      have kbig : B ≤ k^2*B := Nat.le_mul_of_pos_left B (Nat.pow_pos (by omega))
      omega
    have row (j : ℕ) (hj : j<8) :
        3*D+g ≤ 8*boxCount (v-(j+1)) (k-2) [k-8,k-8] ∧
        3*D+g ≤ 8*boxCount (v-4) (k-2) [k-11,k] := by
      have lower (w a b : ℕ) (room : v-3*k≤w-(a+b)) (coef : 330*k^2 ≤ 99*(8*a*b)) :
          3*D+g ≤ 8*boxCount w (k-2) [a,b] := by
        have lb := box_lower_product [a,b] w (k-2) (by simp; omega)
        simp only [List.prod_cons,List.prod_nil,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil,
          Nat.mul_one,Nat.add_zero,Nat.reduceAdd,show k-2-2=k-4 by omega] at lb
        have h := (Nat.mul_le_mul_left (a*b) (Nat.choose_le_choose (k-4) room)).trans lb
        change (a*b)*L ≤ boxCount w (k-2) [a,b] at h
        have up := Nat.mul_le_mul_left (k^2) keep
        have cert := Nat.mul_le_mul_right L coef
        rw [show k^2*(99*B)=99*(k^2*B) by ring,show k^2*(100*L)=100*(k^2*L) by ring] at up
        rw [Nat.mul_assoc 330,show 99*(8*a*b)*L=99*(8*(a*b*L)) by ring] at cert
        have boosted := Nat.mul_le_mul_left 8 h
        have kbig : B ≤ k^2*B := Nat.le_mul_of_pos_left B (Nat.pow_pos (by omega))
        omega
      constructor
      · apply lower _ _ _ (by omega)
        obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk; rw [ei,show 100+i-8=92+i by omega]; ring_nf; omega
      · apply lower _ _ _ (by omega)
        obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk; rw [ei,show 100+i-11=89+i by omega]; ring_nf; omega
    have gap := three_block_cost (N := n-1) (by omega : 3≤k)
    have ref := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
      (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
      (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
    simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at ref
    let budget := boxCount (n-1) (k-1) [k,k,k]-(coversOf (univ.erase c.center) (k-1) c.core).card+g
    change _ ≤ boxCount (n-1) (k-1) [k-1,k-1,k-1]+3*D at gap
    have bound : budget≤3*D+g := by dsimp [budget]; omega
    have extra := Nat.choose_le_choose (k-4) (by omega : v-3*k≤v-3)
    have copy := extremal_of_window_certificate (L := 4) (q := 8) (cap := 15) (g := g)
      (by omega) (by omega) (by decide) (by omega) (by decide) (by decide) c F sz hi cov great x le_rfl
      (by change g<(v-3).choose (k-4)+6; change L≤_ at extra; omega) (far_defects hk hn small) (by
        change budget ≤ boxCount v (k-1) [k-4-1,4+1,k] ∧
          budget ≤ (∑ i ∈ range (k-4), boxCount (v-4) (k-2) [i+1,k]) ∧
          budget ≤ ∑ j ∈ range 8, boxCount (v-(j+1)) (k-2) [k-2*4,k-2*4]
        refine ⟨bound.trans (price _ _ _ _ (by omega) ?_),?_,?_⟩
        · obtain ⟨i,ei⟩ := Nat.exists_eq_add_of_le hk
          rw [ei,show 100+i-4-1=95+i by omega]; ring_nf; omega
        · let f (i : ℕ) := boxCount (v-4) (k-2) [i+1,k]
          have tail := sum_le_sum (s := range 8) (fun j hj => box_mono_blocks (v-4) (k-2)
            (.cons (show k-11 ≤ k-12+j+1 by omega) (.cons (le_refl k) .nil)))
          rw [sum_const_nat (fun _ _ => rfl),card_range] at tail
          have spl := sum_range_add f (k-12) 8
          rw [show k-12+8=k-4 by omega] at spl
          change budget≤∑ j ∈ range (k-4), f j
          change _ ≤ ∑ j ∈ range 8, f (k-12+j) at tail
          have last := (row 0 (by decide)).2
          omega
        · have total := sum_le_sum (s := range 8) (fun j hj => (row j (mem_range.mp hj)).1)
          rw [sum_const_nat (fun _ _ => rfl),card_range,← mul_sum] at total
          simp only [Nat.reduceMul]; omega)
    exact ⟨copy.card_eq.le,fun _ => copy,IsCopy.card_eq⟩
  · exact ⟨by omega,fun he => False.elim (by omega),IsCopy.card_eq⟩

end Tau4Covering
