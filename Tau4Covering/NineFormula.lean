module

public import Tau4Covering.NineCounter

/-! # A verified SAT translation of the finite upper bound in Appendix Д.3 -/

@[expose] public section

namespace Tau4Covering.Nine
open Finset
open Std.Sat

def edges : List Edge := ((List.finRange 9).sublistsLen 4).map List.toFinset
def threes : List Edge := ((List.finRange 9).sublistsLen 3).map List.toFinset
def fixed (p : ℕ) : List Edge :=
  let marks : List Point := if p=3 then [3,4,5] else [3,4,5,6]
  outsideFour :: marks.map (fun x => insert x firstThree)

def compatible (p : ℕ) : List Edge := edges.filter (fun A => decide (A ∉ fixed p) &&
  (fixed p).all (fun B => decide (¬Disjoint A B)))

def intersectionClauses : Formula := edges.flatMap (fun A => ((edges.drop (edges.idxOf A+1)).filter
  (fun B => decide (Disjoint A B))).map (fun B => [unit A false,unit B false]))

def coverClauses : Formula := threes.map (fun T => (edges.filter (fun A => decide (Disjoint T A))).map (unit · true))

def capClauses (p : ℕ) : Formula := threes.flatMap (fun T =>
  (((edges.filter (fun A => decide (T ⊆ A))).sublistsLen (p+1))).map (fun J => J.map (unit · false)))

def raw (p : ℕ) : Formula :=
  let rest := compatible p
  let target := 42-(fixed p).length
  capClauses p ++ (fixed p).map (fun A => [unit A true]) ++ intersectionClauses ++ coverClauses ++
    counter 8 target rest ++ [[((rest,target),true)]]

private theorem edges_correct : edges.Nodup ∧ edges.toFinset=quads ∧ threes.toFinset=triples := by decide +kernel

theorem raw_satisfied {p : ℕ} (pcase : p=3 ∨ p=4) (F : Family Point) (ok : FourAdmissible 9 F) (big : 42≤F.card)
    (petals : ∀ a ∈ standardPetals p, insert a firstThree ∈ F) (out : outsideFour ∈ F)
    (cap : ∀ T ∈ triples,degree F T≤p) : ∀ cl ∈ raw p, valid F cl := by
  have full (A : Edge) (h : A ∈ F) : A ∈ edges := by
    apply List.mem_toFinset.mp
    rw [edges_correct.2.1]; exact mem_powersetCard.mpr ⟨subset_univ _,ok.1 h⟩
  have three (T : Edge) (h : T ∈ threes) : T ∈ triples := edges_correct.2.2 ▸ List.mem_toFinset.mpr h
  have fxd (A : Edge) (h : A ∈ fixed p) : A ∈ F := by
    rcases pcase with hp|hp <;> subst p
    all_goals
      rcases List.mem_cons.mp h with rfl|hs
      · exact out
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
        apply petals
        simpa [standardPetals,outsideFour] using hz
  have all_in : ∀ A ∈ F \ (fixed p).toFinset, A ∈ ((compatible p).filter (fun E => decide (E ∈ F))).toFinset := by
    intro A h
    obtain ⟨hF,notfixed⟩ := mem_sdiff.mp h
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,compatible,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq]
    exact ⟨⟨full A hF,fun m => notfixed (List.mem_toFinset.mpr m),fun B hB => ok.2.1 hF (fxd B hB)⟩,hF⟩
  have m := (card_le_card all_in).trans (List.toFinset_card_le _)
  have size := card_sdiff_add_card_eq_card (show (fixed p).toFinset ⊆ F by intro A h; exact fxd A (List.mem_toFinset.mp h))
  have small : (fixed p).toFinset.card≤(fixed p).length := List.toFinset_card_le _
  intro cl hcl
  simp only [raw,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hcl
  rcases hcl with ((((h|h)|h)|h)|h)|rfl
  · obtain ⟨T,ht,J,hJ,rfl⟩ : ∃ T ∈ threes, ∃ J ∈ (edges.filter (fun A => decide (T ⊆ A))).sublistsLen (p+1),
        J.map (unit · false)=cl := by simpa [capClauses] using h
    obtain ⟨sub,sz⟩ := List.mem_sublistsLen.mp hJ
    have nd := sub.nodup (edges_correct.1.filter _)
    obtain ⟨A,ha,no⟩ : ∃ A ∈ J,A ∉ F := by
      by_contra! yes
      have inside : J.toFinset ⊆ F.filter (T ⊆ ·) := by
        intro A hA; have ma := List.mem_toFinset.mp hA
        exact mem_filter.mpr ⟨yes A ma,of_decide_eq_true (List.mem_filter.mp (sub.subset ma)).2⟩
      have more := card_le_card inside; rw [List.toFinset_card_of_nodup nd,sz] at more
      have limit := cap T (three T ht); unfold degree at limit; omega
    exact ⟨unit A false,List.mem_map.mpr ⟨A,ha,rfl⟩,by simp [unit,no]⟩
  · obtain ⟨A,ha,rfl⟩ := List.mem_map.mp h
    exact ⟨unit A true,by simp,by simp [unit,fxd A ha]⟩
  · obtain ⟨A,_,B,found,rfl⟩ : ∃ A ∈ edges, ∃ B ∈ (edges.drop (edges.idxOf A+1)).filter
        (fun B => decide (Disjoint A B)), [unit A false,unit B false]=cl := by simpa [intersectionClauses] using h
    have sep := of_decide_eq_true (List.mem_filter.mp found).2
    by_cases hA : A ∈ F
    · have hB : B ∉ F := fun hb => ok.2.1 hA hb sep
      exact ⟨unit B false,by simp,by simp [unit,hB]⟩
    · exact ⟨unit A false,by simp,by simp [unit,hA]⟩
  · obtain ⟨T,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨A,ha,dis⟩ : ∃ A ∈ F, Disjoint T A := by
      by_contra! bad
      have c := ok.2.2 T (fun A hA => not_disjoint_iff.mp (bad A hA))
      have sz := (mem_powersetCard.mp (three T ht)).2; omega
    exact ⟨unit A true,List.mem_map.mpr ⟨A,List.mem_filter.mpr ⟨full A ha,decide_eq_true dis⟩,rfl⟩,by simp [unit,ha]⟩
  · exact counter_sound F _ _ _ cl h
  · refine ⟨_,List.mem_cons_self,?_⟩
    simp only [value,decide_eq_true_eq,List.countP_eq_length_filter]
    omega

/-- The two clauses of the finite computation suffice for the original maximum. -/
theorem nine_upper_of_refutations (a : (encode (raw 3)).Unsat) (b : (encode (raw 4)).Unsat)
    (F : Family Point) (ok : FourAdmissible 9 F) : F.card≤41 := by
  by_contra! big
  obtain ⟨p,h,G,ad,size,petals,out,cap⟩ := normalize F ok (by omega)
  have impossible := encoded_satisfiable G (raw p) (raw_satisfied h G ad size petals out cap)
  rcases h with rfl|rfl
  · exact impossible a
  · exact impossible b

end Tau4Covering.Nine
