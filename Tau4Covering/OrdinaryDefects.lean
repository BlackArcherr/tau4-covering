module

public import Tau4Covering.LongBudget
public import Tau4Covering.DefectNumbers
import Mathlib.Tactic.Ring

/-! # The ordinary defect patterns in Proposition 6.7 -/

@[expose] public section

namespace Tau4Covering

private theorem grow_first {N k c : ℕ} (hk : k ≤ N) (hc : 1 ≤ c) (hck : c ≤ k)
    (y z : ℕ) (hy : k-15 ≤ y) (hz : k-15 ≤ z) :
    boxCount N (k-1) [k-c,y,z]+gain (N-k) k c ≤ boxCount N (k-1) [k-1,y,z] := by
  have split := box_split N (k-1) (k-c) (c-1) [y,z]
  rw [show k-c+(c-1)=k-1 by omega,show N-(k-c)=N-k+c by omega] at split
  have hh := box_mono_blocks (N-k+c) (k-1) (List.Forall₂.cons (le_refl (c-1)) (.cons hy (.cons hz .nil)))
  dsimp [gain]; omega

private theorem grow_second {N k c : ℕ} (hk : k ≤ N) (hc : 1 ≤ c) (hck : c ≤ k)
    (x z : ℕ) (hx : k-15 ≤ x) (hz : k-15 ≤ z) :
    boxCount N (k-1) [x,k-c,z]+gain (N-k) k c ≤ boxCount N (k-1) [x,k-1,z] := by
  have hh := grow_first hk hc hck x z hx hz
  rwa [box_perm (List.Perm.swap x (k-c) [z]) _ _,box_perm (List.Perm.swap x (k-1) [z]) _ _] at hh

private theorem grow_third {N k c : ℕ} (hk : k ≤ N) (hc : 1 ≤ c) (hck : c ≤ k)
    (x y : ℕ) (hx : k-15 ≤ x) (hy : k-15 ≤ y) :
    boxCount N (k-1) [x,y,k-c]+gain (N-k) k c ≤ boxCount N (k-1) [x,y,k-1] := by
  rw [box_comm_three N (k-1) x y (k-c),box_comm_three N (k-1) x y (k-1)]
  exact grow_first hk hc hck x y hx hy

/-- All patterns except the FOT pattern and the exceptional (0,1,2)
cost a full reference tail once impossible patterns are excluded. -/
theorem ordinary_defect_bound {N k a b c : ℕ} (hk : 1000 ≤ k) (hn : 12*k-1 ≤ N)
    (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 15)
    (ordinary : (1 ≤ a ∧ 2 ≤ c) ∨ (a=0 ∧ ((b=1 ∧ 3 ≤ c) ∨ 2 ≤ b))) :
    let v := N-k
    boxCount N (k-1) [k-a,k-b,k-c] + tailBound v k a + tailBound v k b + tailBound v k c + referenceTail v k ≤
      boxCount N (k-1) [k-1,k-1,k-1]+3*referenceTail v k := by
  let v := N-k
  let T := referenceTail v k
  let D := pointLoss v k
  let η := tailBound v k
  let g := gain v k
  let d := k-1
  let box (x y z : ℕ) := boxCount N d [x,y,z]
  change box (k-a) (k-b) (k-c) + η a + η b + η c + T ≤ box d d d + 3*T
  have hv : 11*k-1 ≤ v := by dsimp [v]; omega
  have p₂ (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 15) : 2*η i + D ≤ 2*g i := by
    obtain ⟨eq,gt⟩ := defect_price (v := v) hk hv lo hi
    by_cases h : i=2
    · exact eq h
    · have h₃ := gt (by omega)
      change 4*η i+5*D ≤ 4*g i at h₃; omega
  have p₁ (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 15) : 4*η i ≤ 4*g i+4*T+D := by
    by_cases h : i=1
    · subst i; exact (unit_defect_price hk hv).trans (by change 4*T+D ≤ _; omega)
    · have := p₂ i (by omega) hi; omega
  rcases ordinary with h | ⟨rfl,h⟩
  · have h₁ := grow_first (N := N) (by omega : k ≤ N) h.1 (by omega) (k-b) (k-c) (by omega) (by omega)
    have h₂ := grow_second (N := N) (by omega : k ≤ N) (by omega : 1 ≤ b) (by omega) d (k-c) (by dsimp [d]; omega) (by omega)
    have h₃ := grow_third (N := N) (by omega : k ≤ N) (by omega : 1 ≤ c) (by omega) d d (by dsimp [d]; omega) (by dsimp [d]; omega)
    change box (k-a) (k-b) (k-c)+g a ≤ box d (k-b) (k-c) at h₁
    change box d (k-b) (k-c)+g b ≤ box d d (k-c) at h₂
    change box d d (k-c)+g c ≤ box d d d at h₃
    have qa := p₁ a h.1 (by omega)
    have qb := p₁ b (by omega) (by omega)
    have qc := p₂ c h.2 hc
    omega
  · simp only [Nat.sub_zero]
    have zero : η 0=0 := by simp [η,tailBound]
    rw [zero,Nat.add_zero]
    have hb : 1 ≤ b := by rcases h with ⟨h,_⟩ | h <;> omega
    have h₂ := grow_second (N := N) (by omega : k ≤ N) hb (by omega) k (k-c) (by omega) (by omega)
    have h₃ := grow_third (N := N) (by omega : k ≤ N) (by omega : 1 ≤ c) (by omega) k d (by omega) (by dsimp [d]; omega)
    change box k (k-b) (k-c)+g b ≤ box k d (k-c) at h₂
    change box k d (k-c)+g c ≤ box k d d at h₃
    have h₄ := box_add_point N (k-2) d [d,d]
    rw [show d+1=k by dsimp [d]; omega,show k-2+1=d by dsimp [d]; omega,show N-d-1=v by dsimp [d,v]; omega] at h₄
    have inc := box_mono_blocks v (k-2) (List.Forall₂.cons (Nat.sub_le k 1) (.cons (Nat.sub_le k 1) .nil))
    change _ ≤ D at inc
    change box k d d = box d d d + _ at h₄
    change boxCount v (k-2) [d,d] ≤ D at inc
    rcases h with ⟨h1,h3⟩ | h2
    · have qb := p₁ b hb (by omega)
      have qc := (defect_price hk hv (by omega) hc).2 h3
      change 4*η c+5*D ≤ 4*g c at qc
      omega
    · have hb' := p₂ b h2 (by omega)
      have hc' := p₂ c (by omega) hc
      omega

end Tau4Covering
