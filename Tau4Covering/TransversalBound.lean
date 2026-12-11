module

public import Tau4Covering.Basic

/-! # The uniform upper bound for the number of transversals (Lemma U) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

@[simp] theorem covers_insert_edge {F : Family α} {E D : Finset α} :
    Covers (insert E F) D ↔ (∃ a ∈ D, a ∈ E) ∧ Covers F D := by
  simp [Covers]

theorem no_covers_of_empty_inter {V A : Finset α} {F : Family α}
    (hA : A ∈ F) (h : ¬ (A ∩ V).Nonempty) (r : ℕ) : coversOf V r F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro D hD
  obtain ⟨hs, _, hcov⟩ := mem_coversOf.mp hD
  obtain ⟨a, ha, haA⟩ := hcov A hA
  exact h ⟨a, mem_inter.mpr ⟨haA, hs ha⟩⟩

omit [DecidableEq α] in
private theorem no_zero_covers {V A : Finset α} {F : Family α} (hA : A ∈ F) :
    coversOf V 0 F = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro D hD
  obtain ⟨_, hc, hcov⟩ := mem_coversOf.mp hD
  obtain ⟨a, ha, _⟩ := hcov A hA
  simp [card_eq_zero.mp hc] at ha

private theorem trim_edge {W B : Finset β} {b : β} (G : Family β) (r : ℕ) :
    coversOf (W.erase b) r (insert (insert b B) G) =
      coversOf (W.erase b) r (insert B G) := by
  ext D
  simp only [mem_coversOf, covers_insert_edge, mem_insert]
  grind [subset_erase]

/-- The available ground set after each successive point in an ordered block is removed. -/
def prefixComplements (V : Finset α) : List α → List (Finset α)
  | [] => []
  | x :: xs => V.erase x :: prefixComplements (V.erase x) xs

/-- Lemma 2.1, the first-point rule. At each position, reserve the first selected
point and choose the remaining points outside the prefix ending there. -/
theorem firstPointRule (V : Finset α) (xs : List α) (G : Family α) (r : ℕ)
    (hn : xs.Nodup) (hs : xs.toFinset ⊆ V) (hd : ∀ E ∈ G, Disjoint xs.toFinset E) :
    (coversOf V (r+1) (insert xs.toFinset G)).card =
      ((prefixComplements V xs).map fun W => (coversOf W r G).card).sum := by
  induction xs generalizing V with
  | nil =>
    have h := no_covers_of_empty_inter (V := V) (F := insert ∅ G) (mem_insert_self ..)
      (by simp) (r+1)
    simp [prefixComplements, h]
  | cons x xs ih =>
    have hx : x ∈ V := hs (by simp)
    have havoid (E) (he : E ∈ G) : x ∉ E :=
      disjoint_left.mp (hd E he) (by simp)
    have haway : away (insert (insert x xs.toFinset) G) x = G := by
      ext E; simp only [mem_away, mem_insert]; grind
    have hxs : xs.toFinset ⊆ V.erase x := by
      apply subset_erase.mpr
      have htail : xs.toFinset ⊆ (x :: xs).toFinset := by simp
      exact ⟨htail.trans hs, by simpa using (List.nodup_cons.mp hn).1⟩
    have hdis (E) (he : E ∈ G) : Disjoint xs.toFinset E :=
      (hd E he).mono_left (by simp)
    simp only [List.toFinset_cons, card_coversOf_succ hx, trim_edge, haway,
      prefixComplements, List.map_cons, List.sum_cons]
    rw [ih _ (List.nodup_cons.mp hn).2 hxs hdis, Nat.add_comm]

/-- Comparison with an additional distinguished edge. Induct on the size of the
comparison block. The two summands count covers avoiding or using the next point. -/
theorem compare_first_edge (m t : ℕ) (G : Family β)
    (ih : ∀ (V : Finset α) (W : Finset β) (F : Family α) (r : ℕ),
      V.card = W.card → (∀ E ∈ F, E.card ≤ m) → CoverAtLeast F t →
      (∀ E ∈ G, E ⊆ W) → (coversOf V r F).card ≤ (coversOf W r G).card)
    (F : Family α) (A : Finset α) (hA : A ∈ F)
    (hsize : ∀ E ∈ F, E.card ≤ m) (ht : CoverAtLeast F (t + 1))
    (B : Finset β) (V : Finset α) (W : Finset β) (r : ℕ)
    (hVW : V.card = W.card) (hsmall : (A ∩ V).card ≤ B.card) (hB : B ⊆ W)
    (hG : ∀ E ∈ G, E ⊆ W) (hdis : ∀ E ∈ G, Disjoint B E) :
    (coversOf V r F).card ≤ (coversOf W r (insert B G)).card := by
  induction B using Finset.induction_on generalizing V W r with
  | empty =>
    have hempty : A ∩ V = ∅ := card_eq_zero.mp (by simpa using hsmall)
    rw [no_covers_of_empty_inter hA (by simp [hempty])]
    simp
  | @insert b B hb inner =>
    by_cases h : (A ∩ V).Nonempty
    · obtain ⟨a, ha⟩ := h
      obtain ⟨haA, haV⟩ := mem_inter.mp ha
      have hbW := hB (mem_insert_self b B)
      have havoid (E) (hE : E ∈ G) : b ∉ E :=
        fun he => disjoint_left.mp (hdis E hE) (mem_insert_self ..) he
      have hG' (E) (hE : E ∈ G) : E ⊆ W.erase b :=
        subset_erase.mpr ⟨hG E hE, havoid E hE⟩
      have heq : (V.erase a).card = (W.erase b).card := by
        rw [card_erase_of_mem haV, card_erase_of_mem hbW, hVW]
      cases r with
      | zero => simp [no_zero_covers hA]
      | succ r =>
        rw [card_coversOf_succ haV, card_coversOf_succ hbW, trim_edge]
        have haway : away (insert (insert b B) G) b = G := by
          ext E
          simp only [mem_away, mem_insert]
          grind
        rw [haway]
        apply Nat.add_le_add
        · apply inner _ _ _ heq
          · have hid : A ∩ V.erase a = (A ∩ V).erase a := by ext; simp; tauto
            rw [hid, card_erase_of_mem ha]
            rw [card_insert_of_notMem hb] at hsmall
            omega
          · apply subset_erase.mpr
            exact ⟨(subset_insert ..).trans hB, hb⟩
          · exact hG'
          · exact fun E hE => (hdis E hE).mono_left (subset_insert ..)
        · exact ih _ _ _ _ heq (fun E hE => hsize E (mem_away.mp hE).1)
            (coverAtLeast_away ht) hG'
    · simp [no_covers_of_empty_inter hA h]

/-- Lemma U (3.1). On two ground sets of the same size, a family of rank at most
`m` with covering number at least the number of blocks has at most as many
`r`-covers as a family of pairwise disjoint blocks of size `m`. -/
theorem lemmaU (V : Finset α) (W : Finset β) (F : Family α)
    (blocks : List (Finset β)) (m r : ℕ) (hVW : V.card = W.card)
    (hsize : ∀ E ∈ F, E.card ≤ m) (ht : CoverAtLeast F blocks.length)
    (hblocks : ∀ B ∈ blocks, B ⊆ W ∧ B.card = m)
    (hdis : blocks.Pairwise Disjoint) :
    (coversOf V r F).card ≤ (coversOf W r blocks.toFinset).card := by
  induction blocks generalizing V W F r with
  | nil =>
    have hs : coversOf V r F ⊆ V.powersetCard r := filter_subset ..
    have hnil : coversOf W r (∅ : Family β) = W.powersetCard r := by
      ext D
      simp [Covers]
    simpa [hnil, card_powersetCard, hVW] using card_le_card hs
  | cons B Bs rec =>
    have hF : F.Nonempty := by
      by_contra! h
      have h0 := ht ∅ (by simp [h, Covers])
      simp at h0
    obtain ⟨A, hA⟩ := hF
    obtain ⟨hB, hc⟩ := hblocks B (.head ..)
    obtain ⟨hd, hd'⟩ := List.pairwise_cons.mp hdis
    simp only [List.toFinset_cons]
    apply compare_first_edge m Bs.length Bs.toFinset _ F A hA hsize ht B V W r hVW
    · rw [hc]
      exact (card_le_card inter_subset_left).trans (hsize A hA)
    · exact hB
    · exact fun E hE => (hblocks E (.tail _ (List.mem_toFinset.mp hE))).1
    · exact fun E hE => hd E (List.mem_toFinset.mp hE)
    · intro V' W' F' r' hVW' hsize' ht' hsub
      exact rec V' W' F' r' hVW' hsize' ht'
        (fun E hE => ⟨hsub E (List.mem_toFinset.mpr hE), (hblocks E (.tail _ hE)).2⟩) hd'

/-- A concrete comparison family exists whenever the ground set has room for the blocks. -/
theorem exists_disjoint_blocks (V : Finset α) (t m : ℕ) (h : t*m ≤ V.card) :
    ∃ B : List (Finset α), B.length = t ∧ B.Pairwise Disjoint ∧
      ∀ E ∈ B, E ⊆ V ∧ E.card = m := by
  induction t generalizing V with
  | zero => exact ⟨[], by simp⟩
  | succ t ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq (s := V) (n := m) (by omega)
    obtain ⟨B, hlen, hd, hs⟩ := ih (V \ S) (by rw [card_sdiff_of_subset hS, hc]; omega)
    refine ⟨S :: B, by simp [hlen], List.pairwise_cons.mpr ⟨?_, hd⟩, ?_⟩
    · exact fun E hE => disjoint_sdiff.mono_right (hs E hE).1
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | he
      · exact ⟨hS, hc⟩
      · exact ⟨(hs E he).1.trans sdiff_subset, (hs E he).2⟩

/-- Pairwise disjoint blocks attain the bound in Lemma U. -/
theorem disjoint_blocks_coverAtLeast (B : List (Finset α)) (hd : B.Pairwise Disjoint) :
    CoverAtLeast B.toFinset B.length := by
  induction B with
  | nil => exact fun _ _ => Nat.zero_le _
  | cons A B ih =>
    obtain ⟨hA, hB⟩ := List.pairwise_cons.mp hd
    intro D hD
    obtain ⟨⟨x, hx, hxA⟩, htail⟩ := covers_insert_edge.mp (by simpa using hD)
    have hc : Covers B.toFinset (D.erase x) := by
      intro E hE
      obtain ⟨a, ha, haE⟩ := htail E hE
      refine ⟨a, mem_erase.mpr ⟨?_, ha⟩, haE⟩
      rintro rfl
      exact disjoint_left.mp (hA E (List.mem_toFinset.mp hE)) hxA haE
    have hle := ih hB _ hc
    rw [card_erase_of_mem hx] at hle
    have := card_pos.mpr ⟨x, hx⟩
    simp only [List.length_cons]; omega

/-- Corollary 3.2 on a single ground set. Three disjoint k-sets witness an attained
upper bound on the number of (k-1)-covers of any family as in the corollary. -/
theorem threeBlockBound (V : Finset α) (k : ℕ) (hV : 3*k ≤ V.card) :
    ∃ B : List (Finset α), B.length = 3 ∧ B.Pairwise Disjoint ∧
      (∀ E ∈ B, E ⊆ V ∧ E.card = k) ∧ CoverAtLeast B.toFinset 3 ∧
      ∀ F : Family α, (∀ E ∈ F, E.card = k) → CoverAtLeast F 3 →
        (coversOf V (k-1) F).card ≤ (coversOf V (k-1) B.toFinset).card := by
  obtain ⟨B, hlen, hd, hb⟩ := exists_disjoint_blocks V 3 k hV
  refine ⟨B, hlen, hd, hb, by simpa [hlen] using disjoint_blocks_coverAtLeast B hd, ?_⟩
  intro F hsize ht
  exact lemmaU V V F B k _ rfl (fun E hE => (hsize E hE).le) (by simpa [hlen] using ht) hb hd

end Tau4Covering
