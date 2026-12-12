module

public import Tau4Covering.StabilityStatement
public import Tau4Covering.RoundedCore
public import Tau4Covering.ExactMargins
public import Tau4Covering.WindowExample
public import Tau4Covering.FourSets
public import Tau4Covering.Main

/-! # The extremal function and the main theorem in the notation of the article -/

@[expose] public section
namespace Tau4Covering.Article
open Finset
open scoped Classical

variable {n k t : ℕ}

/-- Admissibility uses the hitting-set definition and places no restriction on
the labelling or on the degree of any distinguished point. -/
def Admissible (k t : ℕ) (F : Family (Fin n)) : Prop :=
  (∀ A ∈ F, A.card = k) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
  ∀ D, Covers F D → t ≤ D.card

/-- The maximum size, with value zero if the class is empty. -/
noncomputable def c (n k t : ℕ) : ℕ :=
  (univ.filter (Admissible (n := n) k t)).sup Finset.card

def Maximizer (k t : ℕ) (F : Family (Fin n)) :=
  Admissible k t F ∧ F.card = c n k t

theorem cover_iff_avoidance (F : Family (Fin n)) (t : ℕ) :
    (∀ D, Covers F D → t ≤ D.card) ↔
      ∀ D : Finset (Fin n), D.card < t → ∃ A ∈ F, Disjoint D A := by
  constructor
  · intro h D small
    by_contra! no
    exact (h D (fun A ha => not_disjoint_iff.mp (no A ha))).not_gt small
  · intro h D cov
    by_contra! small
    obtain ⟨A,ha,miss⟩ := h D small
    exact (not_disjoint_iff.mpr (cov A ha)) miss

theorem admissible_iff (F : Family (Fin n)) :
    Admissible k t F ↔ HalfAdmissible n k t F := by
  constructor
  · rintro ⟨sz,i,h⟩
    exact ⟨fun _ a => sz _ a, fun _ a _ b => not_disjoint_iff_nonempty_inter.mpr (i _ a _ b),h⟩
  · rintro ⟨sz,i,h⟩
    exact ⟨fun _ a => sz a, fun _ a _ b => not_disjoint_iff_nonempty_inter.mp (i a b),h⟩

theorem card_le_c {F : Family (Fin n)} (h : Admissible k t F) : F.card ≤ c n k t :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem c_le {m : ℕ} (h : ∀ F : Family (Fin n), Admissible k t F → F.card ≤ m) :
    c n k t ≤ m :=
  Finset.sup_le fun F hF => h F (mem_filter.mp hF).2

theorem maximizer_iff (F : Family (Fin n)) :
    Maximizer k t F ↔ Admissible k t F ∧ ∀ G : Family (Fin n), Admissible k t G → G.card ≤ F.card := by
  constructor
  · rintro ⟨hf,e⟩
    exact ⟨hf,fun _ h => (card_le_c h).trans_eq e.symm⟩
  · rintro ⟨hf,b⟩
    exact ⟨hf,(card_le_c hf).antisymm (c_le b)⟩

/-- Every image of any marked configuration is admissible and has a cover of size four. -/
theorem copy_admissible (hk : 7 ≤ k) (hn : 3*k-2 ≤ n) (C : Config (Fin n) k)
    {F : Family (Fin n)} (copy : IsCopy F C.family) :
    Admissible k 4 F ∧ ∃ D, D.card = 4 ∧ Covers F D := by
  obtain ⟨σ,rfl⟩ := copy
  obtain ⟨i,t,D,szD,cov⟩ := C.family_properties hk (by simpa using hn)
  have size := C.family_sized (by omega)
  change Admissible k 4 (relabel σ C.family) ∧ _
  refine ⟨⟨?_,?_,?_⟩,D.map σ.toEmbedding,by simpa using szD,(covers_relabel σ _ _).mpr cov⟩
  · intro A h
    obtain ⟨B,hB,rfl⟩ := mem_image.mp h
    rw [card_map]; exact size hB
  · intro A hA B hB
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hB
    obtain ⟨a,u,v⟩ := not_disjoint_iff.mp (i hU hV)
    exact ⟨σ a,mem_inter.mpr ⟨mem_map_of_mem _ u,mem_map_of_mem _ v⟩⟩
  · intro P hP
    obtain ⟨Q,rfl⟩ := (Equiv.finsetCongr σ).surjective P
    change 4 ≤ (Q.map σ.toEmbedding).card
    rw [card_map]
    exact t _ ((covers_relabel σ _ _).mp hP)

/-- Theorem 1.1. The equality criterion is an equivalence on all families,
including those for which admissibility has not been assumed. -/
theorem main_theorem (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n) :
    Nonempty (Config (Fin n) k) ∧ ∀ C : Config (Fin n) k,
      c n k 4 = C.family.card ∧
      ∀ F : Family (Fin n), Maximizer k 4 F ↔ IsCopy F C.family := by
  refine ⟨exists_config (by omega) hn,?_⟩
  intro C
  have ref := (copy_admissible (by omega) hn C (C.isCopy C)).1
  have bound (F : Family (Fin n)) (h : Admissible k 4 F) : F.card ≤ C.family.card ∧ (F.card=C.family.card ↔ IsCopy F C.family) := by
    obtain ⟨s,i,t⟩ := (admissible_iff F).mp h
    exact extremal n k hk hn C F s i t
  have e : c n k 4 = C.family.card :=
    (c_le fun F h => (bound F h).1).antisymm (card_le_c ref)
  refine ⟨e,fun F => ⟨?_,?_⟩⟩
  · rintro ⟨h,sz⟩
    exact (bound F h).2.mp (sz.trans e)
  · intro copy
    exact ⟨(copy_admissible (by omega) hn C copy).1,copy.card_eq.trans e.symm⟩

theorem four_maximum {m : ℕ} (a : ∃ F : Family (Fin n), FourAdmissible n F ∧ F.card=m ∧
    ∀ G, FourAdmissible n G → G.card≤m) :
    c n 4 4 = m ∧ ∃ F : Family (Fin n), Maximizer 4 4 F := by
  obtain ⟨F,ok,e,bound⟩ := a
  have ad : Admissible 4 4 F := (admissible_iff _).mpr ok
  have eq := (c_le (n:=n) (k:=4) (t:=4) (fun G h => bound G ((admissible_iff G).mp h))).antisymm
    (e ▸ card_le_c ad : m ≤ c n 4 4)
  exact ⟨eq,F,ad,e.trans eq.symm⟩

end Tau4Covering.Article
