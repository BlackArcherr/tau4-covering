module

public import Tau4Covering.CyclicThirteen

/-! # The specified fourteen-point search in Appendix Д.5 -/

@[expose] public section

namespace Tau4Covering.PuncturedPlanes
open Finset
open scoped Classical

/-- Coordinates are the four low binary digits. Projective points are the
nonzero four-bit vectors and the deleted point has value 1. -/
def orthogonal (a x : ℕ) : Bool :=
  let v := a &&& x
  !(v.testBit 0 ^^ v.testBit 1 ^^ v.testBit 2 ^^ v.testBit 3)

def plane (a : ℕ) : ℕ := (List.range 14).foldl (fun mask i =>
  if orthogonal a (i+2) then mask ||| (1 <<< i) else mask) 0

def base : List ℕ := (((List.range 15).map (·+1)).filter (fun a => !orthogonal a 1)).map plane

def groups : List (List ℕ) := (((List.range 15).map (·+1)).filter (fun a => orthogonal a 1)).map (fun a =>
  ((List.range 14).filter (fun i => !orthogonal a (i+2))).map (fun i => plane a ||| (1 <<< i)))

def points (m : ℕ) : Finset (Fin 14) := univ.filter (fun i => m.testBit i.val)
def family (ms : List ℕ) := (ms.map points).toFinset

inductive Picks : List (List ℕ) → List ℕ → Prop where
  | nil : Picks [] []
  | cons {c cs options rest} (mem : c ∈ options) (others : Picks rest cs) : Picks (options::rest) (c::cs)

def compatibleWith (c : ℕ) (ms : List ℕ) := ms.all (fun a => ms.all (fun b => c &&& a &&& b != 0))

def pairCovers (i : ℕ) (ms : List ℕ) := ms.all (fun a => a.testBit (2*i) || a.testBit (2*i+1))
def check (ms : List ℕ) : List (List ℕ) → Bool
  | [] => (List.range 7).any (fun i => pairCovers i ms)
  | choices::rest => choices.all (fun c => !compatibleWith c ms || check (c::ms) rest)

private theorem extends_compatible {F : Family (Fin 14)}
    (triple : ∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F,(A ∩ B ∩ D).Nonempty)
    {c : ℕ} (hc : points c ∈ F) {ms : List ℕ} (mem : ∀ a ∈ ms,points a ∈ F) : compatibleWith c ms=true := by
  simp only [compatibleWith,List.all_eq_true,bne_iff_ne]
  intro a ha b hb
  obtain ⟨i,hi⟩ := triple _ hc _ (mem _ ha) _ (mem _ hb)
  obtain ⟨u,v,w⟩ := (show i ∈ points c ∧ i ∈ points a ∧ i ∈ points b by simpa using hi)
  have bit : (c &&& a &&& b).testBit i.val=true := by
    simp only [points,mem_filter,mem_univ,true_and] at u v w
    simp [Nat.testBit_and,u,v,w]
  intro e; simp [e] at bit

private theorem impossible {F : Family (Fin 14)} (noTwo : CoverAtLeast F 3)
    (triple : ∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F,(A ∩ B ∩ D).Nonempty)
    (ms : List ℕ) {rest chosen : List _} (pick : Picks rest chosen)
    (checked : check ms rest=true) (inF : ∀ a ∈ ms++chosen, points a ∈ F)
    (onto : ∀ A ∈ F, ∃ a ∈ ms++chosen, points a=A) : False := by
  induction pick generalizing ms with
  | nil =>
    obtain ⟨i,hi,h⟩ := List.any_eq_true.mp checked
    have cap := List.mem_range.mp hi
    let x : Fin 14 := ⟨2*i,by omega⟩; let y : Fin 14 := ⟨2*i+1,by omega⟩
    have cover : Covers F {x,y} := by
      intro A hA; obtain ⟨a,ma,rfl⟩ := onto A hA
      have marks := List.all_eq_true.mp h a (by simpa using ma)
      rcases Bool.or_eq_true_iff.mp marks with bit|bit
      · exact ⟨x,by simp,by simpa [points,x] using bit⟩
      · exact ⟨y,by simp,by simpa [points,y] using bit⟩
    have lb := noTwo _ cover; have ub := card_le_two (a := x) (b := y); omega
  | @cons c cs opts gs hc rem ih =>
    have child := List.all_eq_true.mp checked c hc
    have compat := extends_compatible triple (inF c (by simp)) (fun a h => inF a (List.mem_append_left _ h))
    simp only [compat,Bool.not_true,Bool.false_or] at child
    apply ih (c::ms) child
    · intro a ha; apply inF; simpa [or_left_comm,or_assoc] using ha
    · intro A hA; obtain ⟨a,ma,e⟩ := onto A hA
      exact ⟨a,by simpa [or_left_comm,or_assoc] using ma,e⟩

theorem no_modification_of_check (checked : check base groups=true) (ms : List ℕ) (p : Picks groups ms) :
    let F := family (base++ms)
    ¬((∀ A ∈ F, ∀ B ∈ F, ∀ D ∈ F,(A ∩ B ∩ D).Nonempty) ∧ CoverAtLeast F 3) := by
  dsimp only
  rintro ⟨triple,lower⟩
  apply impossible lower triple base p checked
  · intro a h; exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,h,rfl⟩)
  · intro A h; exact List.mem_map.mp (List.mem_toFinset.mp h)

end Tau4Covering.PuncturedPlanes
