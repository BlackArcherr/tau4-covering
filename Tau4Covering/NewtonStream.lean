module

public import Tau4Covering.NewtonCheck

/-! # Streaming exact arithmetic for large replay certificates

A lane holds a binomial coefficient at its current rank. The next forward
difference is obtained by one exact multiplication and division. The code
never builds a full Pascal triangle or repeatedly indexes a large array. -/

@[expose] public section

namespace Tau4Covering.Newton
open Finset

structure Lane where
  sign : ℤ
  top : ℕ
  rank : ℕ
  value : ℕ
  deriving Inhabited

def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => fastChoose n j*(n-j)/(j+1)

theorem fastChoose_correct (n j : ℕ) : fastChoose n j=n.choose j := by
  induction j with
  | zero => simp [fastChoose]
  | succ j ih => rw [fastChoose,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]

def initLane (x : ℕ) (t : Term) : Lane := ⟨t.coefficient,x+t.offset,t.degree,fastChoose (x+t.offset) t.degree⟩
def nextLane (s : Lane) : Lane := ⟨s.sign,s.top,s.rank-1,s.value*s.rank/(s.top-s.rank+1)⟩

private def laneAt (x i : ℕ) (t : Term) : Lane := ⟨t.coefficient,x+t.offset,t.degree-i,
  if i≤t.degree then (x+t.offset).choose (t.degree-i) else 0⟩

private theorem next_eq {a i : ℕ} (t : Term) (fits : t.degree ≤ a+t.offset) :
    nextLane (laneAt a i t)=laneAt a (i+1) t := by
  unfold nextLane laneAt
  have sub : t.degree-i-1=t.degree-(i+1) := by omega
  rw [sub]
  by_cases h : i<t.degree
  · simp only [h.le,show i+1≤t.degree by omega,ite_true]
    have eq := Nat.choose_succ_right_eq (a+t.offset) (t.degree-(i+1))
    rw [show t.degree-(i+1)+1=t.degree-i by omega,show a+t.offset-(t.degree-(i+1))=a+t.offset-(t.degree-i)+1 by omega] at eq
    rw [eq,Nat.mul_div_cancel _ (by omega)]
  · by_cases eq : i=t.degree
    · simp [eq]
    · simp [show ¬i≤t.degree by omega,show ¬i+1≤t.degree by omega]

/-- The extra integer in finite mode is the current weighted prefix sum. -/
def stream (width : Option ℕ) : ℕ → ℕ → ℕ → ℤ → List Lane → Bool
  | 0,_,_,_,_ => true
  | fuel+1,i,w,acc,lanes =>
    let c := (lanes.map (fun v => v.sign*(v.value : ℤ))).sum
    let s : ℤ := match width with | none => c | some _ => acc+(w:ℤ)*c
    decide (0≤s) && stream width fuel (i+1) (match width with | none => 0 | some h => w*(h-i)/(i+1))
      s (lanes.map nextLane)

def binomialCheck (p : Poly) (d a : ℕ) (width : Option ℕ) : Bool :=
  p.all (fun t => decide (t.degree≤d ∧ t.degree≤a+t.offset)) && stream width (d+1) 0 1 0 (p.map (initLane a))

private theorem total_eq (p : Poly) (a i : ℕ) :
    ((p.map (laneAt a i)).map (fun v => v.sign*(v.value:ℤ))).sum=difference p a i := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih]
    simp only [laneAt,difference,List.map_cons,List.sum_cons]
    split_ifs <;> simp

private theorem advance_eq (p : Poly) (a i : ℕ) (fits : ∀ t ∈ p, t.degree≤a+t.offset) :
    (p.map (laneAt a i)).map nextLane=p.map (laneAt a (i+1)) := by
  rw [List.map_map]; apply List.map_congr_left; exact fun t h => next_eq t (fits _ h)

private theorem finite_stream {p : Poly} {a h : ℕ} (fits : ∀ t ∈ p, t.degree≤a+t.offset)
    (fuel i : ℕ) (acc : ℤ) :
    stream (some h) fuel i (h.choose i) acc (p.map (laneAt a i)) =
      checkSums (fun j => difference p a j*(h.choose j : ℤ)) fuel i acc := by
  induction fuel generalizing i acc with
  | zero => rfl
  | succ fuel ih =>
    rw [stream,checkSums,total_eq,advance_eq _ _ _ fits,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega),mul_comm (h.choose i : ℤ),ih]

private theorem tail_stream {p : Poly} {a : ℕ} (fits : ∀ t ∈ p, t.degree≤a+t.offset)
    (fuel i w : ℕ) (acc : ℤ) (ok : stream none fuel i w acc (p.map (laneAt a i))=true) :
    ∀ j, j<fuel → 0≤difference p a (i+j) := by
  induction fuel generalizing i w acc with
  | zero => omega
  | succ fuel ih =>
    rw [stream,total_eq,advance_eq _ _ _ fits] at ok
    obtain ⟨positive,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro j h
    cases j with
    | zero => simpa only [Nat.add_zero] using of_decide_eq_true positive
    | succ j =>
      have bound := ih (i+1) 0 _ rest j (by omega)
      rwa [show i+1+j=i+(j+1) by omega] at bound

theorem binomialCheck_sound (p : Poly) (d a : ℕ) (width : Option ℕ) (ok : binomialCheck p d a width=true) :
    ∀ x, a≤x → (∀ h, width=some h → x≤a+h) → 0≤eval p x := by
  obtain ⟨bounds,proof⟩ := Bool.and_eq_true_iff.mp ok
  have both (t) (h : t ∈ p) := of_decide_eq_true (List.all_eq_true.mp bounds t h)
  have rank := fun t h => (both t h).1
  have fits := fun t h => (both t h).2
  have init : p.map (initLane a)=p.map (laneAt a 0) := by
    apply List.map_congr_left; intro t ht; simp [initLane,laneAt,fastChoose_correct]
  rw [init] at proof
  intro x lo bound
  cases width with
  | none => exact tail_positive p d a rank (fun i hi => by
      simpa only [Nat.zero_add] using tail_stream fits (d+1) 0 1 0 proof i (by omega)) x lo
  | some h =>
    have proof' : stream (some h) (d+1) 0 (h.choose 0) 0 (p.map (laneAt a 0))=true := by simpa only [Nat.choose_zero_right] using proof
    rw [finite_stream fits] at proof'
    apply finite_positive p d a h rank _ x lo (bound h rfl)
    intro j hj
    have result := checked_sums (fun i => difference p a i*(h.choose i : ℤ)) (d+1) 0 0
      (by decide : (0:ℤ)≤0) proof' j hj
    simpa only [Int.zero_add,Nat.zero_add,prefixSum] using result

end Tau4Covering.Newton
