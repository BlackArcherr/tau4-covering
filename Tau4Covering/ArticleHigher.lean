module

public import Tau4Covering.Article
public import Tau4Covering.HalfEquality

/-! # Maximum-degree points and higher covering thresholds -/

@[expose] public section
namespace Tau4Covering.Article
open Finset
open scoped Classical

variable {n k t : ℕ}

def degree (F : Family (Fin n)) (x : Fin n) := (F.filter (x ∈ ·)).card

theorem degree_add_away (F : Family (Fin n)) (x : Fin n) :
    degree F x + (away F x).card = F.card :=
  card_filter_add_card_filter_not (s:=F) (fun A => x ∈ A)

theorem maximum_degree_iff (F : Family (Fin n)) (x : Fin n) :
    (∀ y, degree F y ≤ degree F x) ↔ (∀ y, (away F x).card ≤ (away F y).card) := by
  apply forall_congr'
  intro y
  have := degree_add_away F x
  have := degree_add_away F y
  omega

/-- Theorem 10.1 on a labelled ground of arbitrary size. -/
theorem core_size (ht : 3≤t) (room : n≤2*k)
    (F : Family (Fin n)) (ad : Admissible k t F) :
    2^t-2 ≤ F.card ∧ (n<2*k → 2^t-1 ≤ F.card) ∧
    (F.card=2^t-2 → n=2*k ∧ F.biUnion id=univ ∧ ∀ x, 2*degree F x=F.card) := by
  obtain ⟨sz,i,cov⟩ := (admissible_iff _).mp ad
  have h := half_core_lower univ ht (by simpa using room) F (fun A _ => subset_univ A) sz i cov
  simp only [card_univ,Fintype.card_fin] at h
  refine ⟨by omega,by omega,?_⟩
  intro eq
  obtain ⟨full,supp,reg⟩ := half_core_regular univ ht (by simpa using room) F
    (fun A _ => subset_univ A) sz i cov eq
  refine ⟨by simpa using full,supp,?_⟩
  intro x
  have := reg x (mem_univ _)
  have := degree_add_away F x
  omega

private theorem threshold (ht : 3≤t) (gap : (2^t).choose 2+2≤k) : 2^t+2≤k := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) ht
  have b := Nat.choose_le_succ_of_lt_half_left (r:=1) (n:=2^t) (by omega)
  rw [Nat.choose_one_right,show 1+1 = (2:ℕ) from rfl] at b
  omega

/-- Theorem 10.2. The large-rank hypothesis alone implies the rank
inequalities used internally by the rounded projective construction. -/
theorem higher_thresholds (ht : 3≤t) (hk : 2^t≤k) (hn : n=2*k+1) :
    let q := 2^t-2
    let S := (2*k).choose (k-1)
    (∀ F : Family (Fin n), Admissible k (t+1) F → F.card+q*(k-1) ≤ S+q.choose 2) ∧
    ((2^(t-1) ∣ k ∨ (2^t).choose 2+2≤k) →
      ∃ F : Family (Fin n), Admissible k (t+1) F ∧ F.card+(q+1)*(k-1)=S) ∧
    ((2^t).choose 2+2≤k →
      ∀ F : Family (Fin n), Admissible k (t+1) F → S ≤ F.card+(q+1)*(k-1) →
        ∀ x, (∀ y, degree F y ≤ degree F x) →
          (away F x).card=q ∨ (away F x).card=q+1) := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) ht
  dsimp only
  rw [show 2^t-2+1=2^t-1 by omega]
  refine ⟨fun F ad => higher_half_upper ht hk hn F ((admissible_iff _).mp ad),?_,?_⟩
  · rintro (div|gap)
    · obtain ⟨G,sz,i,cov,e⟩ := projective_family ht hk div hn
      exact ⟨G,(admissible_iff _).mpr ⟨sz,i,cov⟩,e⟩
    · obtain ⟨G,ad,e⟩ := rounded_projective_family ht (threshold ht gap) gap hn
      exact ⟨G,(admissible_iff _).mpr ad,e⟩
  · intro gap F ad near x mx
    have := higher_half_near ht (threshold ht gap) gap hn F ((admissible_iff _).mp ad)
      near x ((maximum_degree_iff F x).mp mx)
    omega

theorem higher_maximizers (ht : 3≤t) (gap : (2^t).choose 2+2≤k) (hn : n=2*k+1)
    (F : Family (Fin n)) (best : Maximizer k (t+1) F)
    (x : Fin n) (mx : ∀ y, degree F y ≤ degree F x) :
    (away F x).card=2^t-2 ∨ (away F x).card=2^t-1 := by
  have p := Nat.pow_le_pow_right (by decide : 0<2) ht
  have h := higher_half_all ht (threshold ht gap) gap hn F ((admissible_iff _).mp best.1)
    (fun G a => ((maximizer_iff F).mp best).2 G ((admissible_iff _).mpr a))
    x ((maximum_degree_iff F x).mp mx)
  omega

/-- Corollary 10.3, retaining both sufficient conditions for the example. -/
theorem threshold_five (hk : 16≤k) (hn : n=2*k+1) :
    (∀ F : Family (Fin n), Admissible k 5 F →
      F.card+14*(k-1) ≤ (2*k).choose (k-1)+91) ∧
    ((8 ∣ k ∨ 122≤k) → ∃ G : Family (Fin n), Admissible k 5 G ∧
      G.card+15*(k-1)=(2*k).choose (k-1)) ∧
    (122≤k → ∀ F : Family (Fin n), Maximizer k 5 F →
      ∀ x, (∀ y, degree F y ≤ degree F x) → (away F x).card=14 ∨ (away F x).card=15) := by
  have h := higher_thresholds (t:=4) (by decide) hk hn
  exact ⟨h.1,h.2.1,fun gap => higher_maximizers (t:=4) (by decide) gap hn⟩

end Tau4Covering.Article
