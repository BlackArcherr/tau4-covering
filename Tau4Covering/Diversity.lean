module

public import Tau4Covering.TwoIntersecting
public import Tau4Covering.ColexCore

/-! # A diversity bound for the large-ground proof

At a fixed target, shifts either stop with a 2-intersecting section, or cross
a diversity threshold by at most one star of residual sets. Both alternatives
give an intersecting family of the original size with a controlled core. -/

@[expose] public section

namespace Tau4Covering

open Finset
open Finset.Colex
open scoped Classical FinsetFamily

theorem complements_size {α : Type*} [DecidableEq α] (V : Finset α) (F : Family α)
    (hV : ∀ A ∈ F, A ⊆ V) : (F.image (V \ ·)).card = F.card := by
  apply card_image_of_injOn
  intro A ha B hb h
  simpa only [Finset.sdiff_sdiff_eq_self (hV A ha),Finset.sdiff_sdiff_eq_self (hV B hb)]
    using congrArg (V \ ·) h

/-- At least one of two cross-intersecting uniform families has at most a
star's size. This is the integral complete-layer instance of Kruskal–Katona. -/
theorem smaller_cross_family {n : ℕ} (V : Finset (Fin n)) (F G : Family (Fin n)) {s : ℕ}
    (hs : 1 ≤ s) (hV : 2*s ≤ V.card) (hF : F ⊆ V.powersetCard s) (hG : G ⊆ V.powersetCard s)
    (hcross : ∀ A ∈ F, ∀ B ∈ G, ¬Disjoint A B) :
    F.card ≤ (V.card-1).choose (s-1) ∨ G.card ≤ (V.card-1).choose (s-1) := by
  by_cases small : F.card ≤ (V.card-1).choose (s-1)
  · exact Or.inl small
  right
  let d := V.card-s
  let H := F.image (V \ ·)
  have he : H.card = F.card := complements_size V F (fun A ha => (mem_powersetCard.mp (hF ha)).1)
  have hd : (H : Set (Finset (Fin n))).Sized d := by
    intro D hD
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hD
    obtain ⟨haV,hac⟩ := mem_powersetCard.mp (hF ha)
    rw [card_sdiff_of_subset haV,hac]
  have hcard : V.card ≤ n := by simpa using card_le_card (subset_univ V)
  have hsym : (V.card-1).choose d = (V.card-1).choose (s-1) := Nat.choose_symm_of_eq_add (by dsimp [d]; omega)
  have hsd : s ≤ d := by dsimp [d]; omega
  have kk := kruskal_katona_lovasz_form (i := d-s) (r := d) (k := V.card-1) (by omega)
    (by dsimp [d]; omega) (by omega) hd (by rw [he,hsym]; omega)
  rw [← lowerLayer_eq_iterate hsd hd,show d-(d-s) = s by omega] at kk
  have hmiss : lowerLayer s H = misses V s F := (misses_eq_lowerLayer ..).symm
  rw [hmiss] at kk
  have incl : G ⊆ coversOf V s F := by
    intro B hB
    obtain ⟨hv,hc⟩ := mem_powersetCard.mp (hG hB)
    refine mem_coversOf.mpr ⟨hv,hc,?_⟩
    intro A hA
    obtain ⟨x,hxA,hxB⟩ := not_disjoint_iff.mp (hcross A hA B hB)
    exact ⟨x,hxB,hxA⟩
  have h := covers_add_misses V s F
  have hpas := Nat.choose_succ_succ' (V.card-1) (s-1)
  rw [show V.card-1+1 = V.card by omega,show s-1+1=s by omega] at hpas
  have := card_le_card incl
  omega

theorem incoming_stable_two {n : ℕ} (x : Fin n) (F : Family (Fin n))
    (hi : (F : Set (Finset (Fin n))).Intersecting)
    (stable : ∀ j, ∀ A ∈ F, ¬moves x j F A) :
    IntersectsAtLeast 2 (away F x) := by
  intro A ha B hb
  obtain ⟨hA,hxA⟩ := mem_away.mp ha
  obtain ⟨hB,hxB⟩ := mem_away.mp hb
  have pos := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hi hA hB))
  by_contra! hsmall
  obtain ⟨j,hj⟩ := card_eq_one.mp (by omega : (A ∩ B).card=1)
  have hboth : j ∈ A ∩ B := by rw [hj]; simp
  have hF : exchange x j A ∈ F := by by_contra hn; exact stable j A hA ⟨hxA,(mem_inter.mp hboth).1,hn⟩
  obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp (hi hF hB)
  rw [exchange_eq_insert hxA (mem_inter.mp hboth).1] at ha
  rcases mem_insert.mp ha with he | ha
  · exact hxB (he ▸ hb)
  · have hh := mem_inter.mpr ⟨(mem_erase.mp ha).2,hb⟩
    exact (mem_erase.mp ha).1 (mem_singleton.mp (hj ▸ hh))

theorem shift_jump_precise {n k t : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (i j : Fin n) (hne : i ≠ j) (F : Family (Fin n))
    (hs : (F : Set (Finset (Fin n))).Sized k) (hi : (F : Set (Finset (Fin n))).Intersecting)
    (ht : ∀ z, t ≤ (away F z).card) (bad : ¬ ∀ z, t ≤ (away (shift i j F) z).card) :
    ∃ z, (away F z).card ≤ t+(n-3).choose (k-2) := by
  push Not at bad
  obtain ⟨z,hz⟩ := bad
  have eq : z=i := by
    by_contra h
    exact Nat.not_lt_of_ge ((ht z).trans (away_le_shift F h)) hz
  subst z
  let V := ((univ : Finset (Fin n)).erase i).erase j
  let A := link (away F j) i
  let B := link (away F i) j
  have hV : V.card=n-2 := by
    rw [show V.card = _ from card_erase_of_mem (mem_erase.mpr ⟨hne.symm,mem_univ j⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have supp {a b : Fin n} {P : Finset (Fin n)} (hp : P ∈ link (away F b) a) :
      a ∉ P ∧ b ∉ P ∧ P.card = k-1 ∧ insert a P ∈ F := by
    obtain ⟨ha,h⟩ := mem_link_iff.mp hp
    obtain ⟨hF,hb⟩ := mem_away.mp h
    have hc := hs hF
    rw [card_insert_of_notMem ha] at hc
    exact ⟨ha,fun h => hb (mem_insert_of_mem h),by omega,hF⟩
  have sub {P : Finset (Fin n)} (ha : i ∉ P) (hb : j ∉ P) : P ⊆ V :=
    subset_erase.mpr ⟨subset_erase.mpr ⟨subset_univ _,ha⟩,hb⟩
  have aV : A ⊆ V.powersetCard (k-1) := fun P hp =>
    mem_powersetCard.mpr ⟨sub (supp hp).1 (supp hp).2.1,(supp hp).2.2.1⟩
  have bV : B ⊆ V.powersetCard (k-1) := fun P hp =>
    mem_powersetCard.mpr ⟨sub (supp hp).2.1 (supp hp).1,(supp hp).2.2.1⟩
  have cross := smaller_cross_family V A B (by omega : 1 ≤ k-1) (by omega) aV bV (by
    intro P hp Q hq
    obtain ⟨a,ha,hb⟩ := not_disjoint_iff.mp (hi (supp hp).2.2.2 (supp hq).2.2.2)
    apply not_disjoint_iff.mpr
    simp only [mem_insert] at ha hb
    have := (supp hp).2.1; have := (supp hq).2.1
    exact ⟨a,by grind,by grind⟩)
  let R := away (away F i) j
  have hinc : R ⊆ away (shift i j F) i := by
    intro E hE
    obtain ⟨hE,hj⟩ := mem_away.mp hE
    obtain ⟨ho,he⟩ := mem_away.mp hE
    refine mem_away.mpr ⟨?_,he⟩
    rw [shift_as_image]
    exact mem_image.mpr ⟨E,ho,by simp [shiftedEdge,moves,hj]⟩
  have hR := (card_le_card hinc).trans_lt hz
  have e : away (away F j) i = R := by ext; simp [R]; tauto
  have ha := card_away_add_link (away F j) i
  have hb := card_away_add_link (away F i) j
  rw [e] at ha
  change R.card + A.card = _ at ha
  change R.card + B.card = _ at hb
  rw [hV,show k-1-1=k-2 by omega] at cross
  rw [show n-2-1=n-3 by omega] at cross
  rcases cross with hh | hh
  · exact ⟨j,by omega⟩
  · exact ⟨i,by omega⟩

/-- A family with diversity at least t has a size-preserving representative
whose core at some point has size between t and t plus one (k-2)-layer. -/
theorem bounded_core_representative {n k t : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : ∀ x, t ≤ (away F x).card) (i : Fin n) :
    ∃ G : Family (Fin n), ∃ x, G.card=F.card ∧ (G : Set (Finset (Fin n))).Sized k ∧
      (G : Set (Finset (Fin n))).Intersecting ∧ t ≤ (away G x).card ∧
      (away G x).card ≤ t+(n-1).choose (k-2) := by
  by_cases stable : ∀ j, ∀ A ∈ F, ¬moves i j F A
  · have htwo := incoming_stable_two i F hi stable
    have hcard : ((univ : Finset (Fin n)).erase i).card = n-1 := by simp [card_erase_of_mem]
    have hh := two_intersecting_card (univ.erase i) (away F i) hk (by omega) (fun _ ha => hs (mem_away.mp ha).1)
      (fun A ha => subset_erase.mpr ⟨subset_univ _,(mem_away.mp ha).2⟩) htwo
    rw [hcard] at hh
    exact ⟨F,i,rfl,hs,hi,ht i,by omega⟩
  · push Not at stable
    obtain ⟨j,A,ha,hm⟩ := stable
    by_cases keep : ∀ z, t ≤ (away (shift i j F) z).card
    · have hdec := target_away_drops ha hm
      obtain ⟨G,x,hcard,hS,hI,hlo,hhi⟩ := bounded_core_representative hk hn (shift i j F) (shift_size i j hs)
        (intersects_one.mp (shift_intersecting i j (intersects_one.mpr hi))) keep i
      exact ⟨G,x,hcard.trans (shift_card ..),hS,hI,hlo,hhi⟩
    · have hne : i ≠ j := fun eq => hm.1 (eq ▸ hm.2.1)
      obtain ⟨x,hx⟩ := shift_jump_precise hk hn i j hne F hs hi ht keep
      exact ⟨F,x,rfl,hs,hi,ht x,hx.trans (Nat.add_le_add_left (Nat.choose_le_choose _ (show n-3 ≤ n-1 by omega)) _)⟩
termination_by (away F i).card

end Tau4Covering
