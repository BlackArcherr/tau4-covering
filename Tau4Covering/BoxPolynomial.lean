module

public import Tau4Covering.NewtonCertificate
public import Tau4Covering.BoxComparison
public import Tau4Covering.ExtraEdge
import Mathlib.Tactic.Ring

/-! # Sparse binomial polynomials for each box and the complete P2 sum -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private theorem exclude_block (W : Finset α) [DecidableEq α] (B : Finset α) (H : Family α) (r : ℕ) :
    (coversOf W r (insert B H)).card+(coversOf (W \ B) r H).card=(coversOf W r H).card := by
  have eq : coversOf W r H \ coversOf W r (insert B H)=coversOf (W \ B) r H := by
    ext A; simp only [mem_sdiff,mem_coversOf,covers_insert_edge,subset_iff,mem_sdiff]; grind
  have h := card_sdiff_add_card_eq_card (coversOf_antitone (V := W) (r := r) (subset_insert B H))
  rw [eq,Nat.add_comm] at h; exact h

theorem box_exclusion (v r b : ℕ) (ms : List ℕ) (room : b+ms.sum≤v) :
    boxCount v r (b::ms) + boxCount (v-b) r ms=boxCount v r ms := by
  let V := (univ : Finset (Fin v))
  have vc : V.card=v := by simp [V]
  obtain ⟨Bs,sz,dis,sub⟩ := realize_blocks V (b::ms) (by simpa only [List.sum_cons,vc] using room)
  cases Bs with
  | nil => simp at sz
  | cons B Bs =>
    obtain ⟨bc,sc⟩ := List.cons.inj sz
    obtain ⟨sep,ds⟩ := List.pairwise_cons.mp dis
    have bv : B ⊆ V := sub B (by simp)
    have inside (C) (h : C ∈ Bs) : C ⊆ V := sub C (List.mem_cons_of_mem _ h)
    have avoiding (C) (h : C ∈ Bs) : C ⊆ V \ B := fun z hz => mem_sdiff.mpr ⟨inside C h hz,disjoint_left.mp (sep C h).symm hz⟩
    have full := card_disjoint_blocks V (B::Bs) r sub dis
    have left := card_disjoint_blocks (V \ B) Bs r avoiding ds
    have right := card_disjoint_blocks V Bs r inside ds
    rw [vc,sz,List.toFinset_cons] at full
    rw [card_sdiff_of_subset bv,vc,bc,sc] at left
    rw [vc,sc] at right
    simpa only [← full,← left,← right] using exclude_block V B Bs.toFinset r

namespace Newton

def bin (offset degree : ℕ) : Poly := [⟨1,offset,degree⟩]
def constant (n : ℤ) : Poly := [⟨n,0,0⟩]
def scale (c : ℤ) (p : Poly) : Poly := p.map (fun t => {t with coefficient := c*t.coefficient})
def minus (p q : Poly) : Poly := p++scale (-1) q
def combination (l : List (ℤ × Poly)) : Poly := l.flatMap (fun x => scale x.1 x.2)
def box (offset r : ℕ) : List ℕ → Poly
  | [] => bin offset r
  | b::ms => minus (box offset r ms) (box (offset-b) r ms)

@[simp] theorem eval_bin (a r x : ℕ) : eval (bin a r) x=(x+a).choose r := by simp [bin,eval]
@[simp] theorem eval_constant (n : ℤ) (x : ℕ) : eval (constant n) x=n := by simp [constant,eval]
@[simp] theorem eval_append (p q : Poly) (x : ℕ) : eval (p++q) x=eval p x+eval q x := by simp [eval]
@[simp] theorem eval_scale (c : ℤ) (p : Poly) (x : ℕ) : eval (scale c p) x=c*eval p x := by
  induction p with
  | nil => simp [scale,eval]
  | cons t ts ih =>
    change c*t.coefficient*((x+t.offset).choose t.degree : ℤ)+eval (scale c ts) x =
      c*(t.coefficient*((x+t.offset).choose t.degree : ℤ)+eval ts x)
    rw [ih]; ring

@[simp] theorem eval_minus (p q : Poly) (x : ℕ) : eval (minus p q) x=eval p x-eval q x := by simp [minus,sub_eq_add_neg]
@[simp] theorem eval_comb_nil (x : ℕ) : eval (combination []) x=0 := rfl
@[simp] theorem eval_comb_cons (c : ℤ) (p : Poly) (l : List (ℤ × Poly)) (x : ℕ) :
    eval (combination ((c,p)::l)) x=c*eval p x+eval (combination l) x := by
  change eval (scale c p++combination l) x=_
  rw [eval_append,eval_scale]

theorem eval_box (ws : List ℕ) (o r x : ℕ) (enough : ws.sum≤o) :
    eval (box o r ws) x=(boxCount (x+o) r ws : ℤ) := by
  induction ws generalizing o with
  | nil => simp [box]
  | cons a ws ih =>
    simp only [List.sum_cons] at enough
    rw [box,eval_minus,ih o (by omega),ih (o-a) (by omega)]
    have eq := box_exclusion (x+o) r a ws (by omega)
    rw [show x+o-a=x+(o-a) by omega] at eq
    omega

/-- All short-row terms in the P2 test collapse to six binomial terms. -/
def prefixBox (b r k m : ℕ) : Poly := combination [
    ((m:ℤ),bin b r), (-(m:ℤ),bin (b-k) r),
    (-1,bin b (r+1)), (1,bin (b-m) (r+1)),
    (1,bin (b-k) (r+1)), (-1,bin (b-k-m) (r+1))]

theorem eval_prefix (b r k m x : ℕ) (room : m+k≤b) :
    eval (prefixBox b r k m) x=∑ j ∈ range m, (boxCount (x+b) r [j+1,k] : ℤ) := by
  induction m with
  | zero => simp [prefixBox]
  | succ m ih =>
    rw [sum_range_succ,← ih (by omega)]
    have row := eval_box [m+1,k] b r x (by simp; omega)
    rw [← row,prefixBox,prefixBox]
    simp only [box,eval_minus,eval_bin,eval_comb_cons,eval_comb_nil,Int.reduceNeg,Nat.cast_succ]
    have p := Nat.choose_succ_succ' (x+(b-(m+1))) r
    have q := Nat.choose_succ_succ' (x+(b-k-(m+1))) r
    rw [show x+(b-(m+1))+1=x+(b-m) by omega] at p
    rw [show x+(b-k-(m+1))+1=x+(b-k-m) by omega] at q
    rw [show b-(m+1)-k=b-k-(m+1) by omega]
    simp only [add_mul,neg_mul,one_mul] at *; omega

end Newton
end Tau4Covering
