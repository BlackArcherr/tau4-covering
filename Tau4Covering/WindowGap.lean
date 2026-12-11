module

public import Tau4Covering.WindowEstimates
import Mathlib.Tactic.Ring

/-! # Quantitative loss outside the six-edge case in the lower window -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

/-- An integer loss g is at least the rational Δ of Proposition В.5. The
disjunction is the comparison with the minimum of the two rational numbers. -/
def WindowMargin (k s g : ℕ) : Prop :=
  if s=0 then 2*k ≤ 2*g+23 else
    (k+s).choose (k-1) ≤ (s+2)*(g+6*s+7) ∨
    (k+s).choose (k-1) ≤ g+6*s+7+11*(k+s-1).choose (k-1)

private theorem small_window_gap {α : Type*} [DecidableEq α] (V : Finset α) (M : Family α) {k s : ℕ}
    (hk : 10*s+13 ≤ k) (hv : V.card=2*k+s) (sub : ∀ A ∈ M, A ⊆ V)
    (sz : (M : Set (Finset α)).Sized k) (hi : (M : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast M 3) (lo : 7 ≤ M.card) (top : M.card ≤ k+s) :
    ∃ g, 0 < g ∧ WindowMargin k s g ∧
      6*(k+s).choose (k-1)+M.card+g ≤ (misses V (k-1) M).card+6 := by
  let m := M.card
  let U := (k+s).choose (k-1)
  let P := (k+s-1).choose (k-1)
  let L := (misses V (k-1) M).card
  let e := closePairs M (s+1)
  have bon := window_miss_bound V M (by omega) hv sub sz
  change 2*m*U ≤ 2*L+e*P at bon
  have pairs := close_pair_bound M sz hi ht (by omega : (s+1)+2 ≤ k)
  rw [show k-1-(s+1)=k-s-2 by omega] at pairs
  change 3*m*k+e*(k-s-2) ≤ m*(m-1)*(k-1) at pairs
  change 7 ≤ m at lo
  change m ≤ k+s at top
  let g := L+6-(6*U+m)
  change ∃ g, 0 < g ∧ WindowMargin k s g ∧ 6*U+m+g ≤ L+6
  suffices 6*U+m < L+6 ∧ WindowMargin k s g by
    refine ⟨g,by dsimp [g]; omega,this.2,by dsimp [g]; omega⟩
  by_cases zero : s=0
  · have u : U=k := by dsimp [U]; rw [zero,Nat.add_zero,
      Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
    have p : P=1 := by simp [P,zero]
    rw [u,p,Nat.mul_one] at bon
    rw [zero,Nat.sub_zero] at pairs
    have h := window_zero_margin lo (by omega) bon pairs
    simp only [WindowMargin,zero,ite_true]
    dsimp [g]; rw [u]; omega
  have hs : 1 ≤ s := by omega
  obtain ⟨rat,D,A⟩ := window_layers hk hs
  change (k+s)*P=(s+1)*U at rat
  change k+s-1+11*P ≤ U at D
  change (s+2)*(6*s+7)<U at A
  have mU : 30 < U := by
    have hh := Nat.mul_le_mul (by omega : 3 ≤ s+2) (by omega : 13 ≤ 6*s+7)
    omega
  simp only [WindowMargin,zero,ite_false]
  change _ ∧ (U ≤ (s+2)*(g+6*s+7) ∨ U ≤ g+6*s+7+11*P)
  by_cases seven : m=7
  · have ee : e ≤ 22 := by
      obtain ⟨p,hp⟩ := close_pairs_even M sz (s+1)
      change e=2*p at hp
      by_contra! h
      have hh := Nat.mul_le_mul_right (k-s-2) (by omega : 24 ≤ e)
      rw [seven] at pairs; omega
    have q := Nat.mul_le_mul_right P ee
    rw [seven] at bon
    dsimp [g]; rw [seven]; exact ⟨by omega,Or.inr (by omega)⟩
  by_cases twelve : 12 ≤ m
  · obtain ⟨S,hS,size⟩ := exists_subset_card_eq twelve
    have lb := window_miss_bound V S (by omega) hv (fun E h => sub E (hS h)) (fun _ h => sz (hS h))
    have cap := close_pairs_total S (s+1)
    rw [size] at lb cap
    have pcap := Nat.mul_le_mul_right P cap
    have mono := card_le_card (misses_mono (V := V) (r := k-1) hS)
    change _ ≤ L at mono
    change 2*12*U ≤ _+_ * P at lb
    dsimp [g]; exact ⟨by omega,Or.inr (by omega)⟩
  have scaled := scaled_pairs hk lo rat pairs
  have times := Nat.mul_le_mul_left 99 bon
  have lower : 6*U+m < L+6 ∧ U ≤ 3*(g+6*s+7) := by
    dsimp [g]
    have hcases : m=8 ∨ m=9 ∨ m=10 ∨ m=11 := by omega
    rcases hcases with h|h|h|h <;> rw [h] at times scaled ⊢ <;> omega
  exact ⟨lower.1,Or.inl (lower.2.trans (Nat.mul_le_mul_right _ (by omega)))⟩

private theorem large_window_gap {k s f S : ℕ} (hk : 10*s+13 ≤ k)
    (h : f+(k+s+1).choose (k-1) ≤ S+(k+s+1) ∨ f+20*(k+s).choose (k-1)<S) :
    ∃ g, 0 < g ∧ WindowMargin k s g ∧ f+6*(k+s).choose (k-1)+g ≤ S+6 := by
  let U := (k+s).choose (k-1)
  let b := k+s
  let g := S+6-(f+6*U)
  suffices f+6*U<S+6 ∧ WindowMargin k s g by
    exact ⟨g,by dsimp [g]; omega,this.2,by change f+6*U+g ≤ _; dsimp [g]; omega⟩
  have rel := Nat.choose_mul_succ_eq b (k-1)
  rw [show b+1-(k-1)=s+2 by dsimp [b]; omega] at rel
  change U*(b+1)=(b+1).choose (k-1)*(s+2) at rel
  change f+(b+1).choose (k-1) ≤ S+(b+1) ∨ f+20*U<S at h
  by_cases zero : s=0
  · have u : U=k := by dsimp [U]; rw [zero,Nat.add_zero,Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
    rw [zero,u] at rel
    have bk : b=k := by simp [b,zero]
    have num : 16*k ≤ k*(k+1)+33 := by
      have lo : 13 ≤ k := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo; ring_nf; omega
    simp only [WindowMargin,zero,ite_true]
    have eq : k*(k+1) = (k+1).choose (k-1)*2 := by simpa only [bk,Nat.zero_add] using rel
    rw [bk,u] at h
    change f+6*U < S+6 ∧ 2*k ≤ 2*(S+6-(f+6*U))+23
    rw [u]
    rcases h with h|h <;> omega
  have hs : 1 ≤ s := by omega
  obtain ⟨_,_,A⟩ := window_layers hk hs
  change (s+2)*(6*s+7)<U at A
  simp only [WindowMargin,zero,ite_false]
  change _ ∧ (U ≤ (s+2)*(g+6*s+7) ∨ _)
  rcases h with h|h
  · have hl := Nat.mul_le_mul_right (s+2) h
    rw [Nat.add_mul,Nat.add_mul,← rel] at hl
    have pos : 0 < s+2 := by omega
    have step : (6*s+13)*U+(b+1)*(s+2) ≤ (b+1)*U+(6*s+13)*(s+2) := by
      have hi : 6*s+13 ≤ b+1 := by dsimp [b]; omega
      have low : s+2 ≤ U := by have := Nat.le_mul_of_pos_right (s+2) (by omega : 0 < 6*s+7); omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj,Nat.add_mul (6*s+13) j,Nat.add_mul (6*s+13) j]
      have := Nat.mul_le_mul_left j low
      omega
    have budget : (s+2)*(f+6*U)+U ≤ (s+2)*(S+6+6*s+7) := by
      rw [Nat.mul_comm U (b+1)] at hl
      have eq : (6*s+13)*U=(s+2)*(6*U)+U := by ring
      rw [eq] at step
      rw [show (6*s+13)*(s+2)=(s+2)*(6+6*s+7) by ring] at step
      rw [Nat.mul_add,show (s+2)*(S+6+6*s+7)=(s+2)*S+(s+2)*(6+6*s+7) by ring]
      rw [Nat.mul_comm f,Nat.mul_comm S] at hl
      omega
    have strict : f+6*U < S+6 := by
      by_contra! hc
      have hh := Nat.mul_le_mul_left (s+2) hc
      rw [show (s+2)*(S+6+6*s+7)=(s+2)*(S+6)+(s+2)*(6*s+7) by ring] at budget
      omega
    refine ⟨strict,Or.inl ?_⟩
    have eq : f+6*U+g+6*s+7=S+6+6*s+7 := by dsimp [g]; omega
    rw [← eq,show (s+2)*(f+6*U+g+6*s+7)=(s+2)*(f+6*U)+(s+2)*(g+6*s+7) by ring] at budget
    omega
  · have big : U ≤ g+6*s+7 := by dsimp [g]; omega
    exact ⟨by omega,Or.inl (big.trans (Nat.le_mul_of_pos_left _ (by omega)))⟩

/-- At every maximum-degree point there are six edges outside the centre,
or the family loses at least the stability margin of Proposition В.5. -/
theorem window_core_cases {k s n : ℕ} (hk : 10*s+13 ≤ k) (hn : n=2*k+1+s)
    (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (x : Fin n) (minimum : ∀ y, (away F x).card ≤ (away F y).card) :
    (away F x).card=6 ∨ ∃ g, 0 < g ∧ WindowMargin k s g ∧
      F.card+6*(k+s).choose (k-1)+g ≤ (n-1).choose (k-1)+6 := by
  let V := (univ : Finset (Fin n)).erase x
  let M := away F x
  have hv : V.card=2*k+s := by simp [V,card_erase_of_mem]; omega
  have sub (A) (h : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,(mem_away.mp h).2⟩
  have size : (M : Set (Finset (Fin n))).Sized k := fun _ h => sz (mem_away.mp h).1
  have inter : (M : Set (Finset (Fin n))).Intersecting := fun _ h _ h' => hi (mem_away.mp h).1 (mem_away.mp h').1
  have cov : CoverAtLeast M 3 := coverAtLeast_away ht
  obtain ⟨five,supp⟩ := support_three_cover V M sub size inter cov
  rw [hv,show 2*k+s-k=k+s by omega] at supp
  by_cases six : M.card=6
  · exact Or.inl six
  right
  have lo : 7 ≤ M.card := by by_contra! h; rw [show M.card=5 by omega] at supp; omega
  by_cases top : M.card ≤ k+s
  · obtain ⟨g,pos,margin,loss⟩ := small_window_gap V M hk hv sub size inter cov lo top
    have upper := (core_reduction (V := univ) (x := x) (r := k-1) (fun _ _ => subset_univ _)
      (by rwa [show k-1+1=k by omega]) hi ht).2
    have total := covers_add_misses V (k-1) M
    rw [show V.card=n-1 by simp [V,card_erase_of_mem]] at total
    change F.card ≤ M.card+(coversOf V (k-1) M).card at upper
    exact ⟨g,pos,margin,by omega⟩
  · exact large_window_gap hk (window_large_core hk hn F sz hi x minimum (by change k+s+1 ≤ M.card; omega))

end Tau4Covering
