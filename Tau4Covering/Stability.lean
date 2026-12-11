module

public import Tau4Covering.LinearStability
public import Tau4Covering.StabilityNumbers
public import Tau4Covering.CoreComparison

/-! # The stability theorem for families outside every copy of C₄ -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

private theorem reference_card {n k : ℕ} (c : Config (Fin n) k) (hk : 7 ≤ k) :
    c.family.card = 6+boxCount (n-1) (k-1) [k-1,k-1,k-1]+3*referenceTail (n-1-k) k := by
  have count := c.transversal_count (V := (univ : Finset (Fin n)).erase c.center) (by omega)
    (subset_erase.mpr ⟨subset_univ _,c.outside.1⟩) (subset_erase.mpr ⟨subset_univ _,c.outside.2.1⟩)
    (subset_erase.mpr ⟨subset_univ _,c.outside.2.2⟩)
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at count
  rw [show n-1-2*k=n-1-k-k by omega] at count
  change _ = _ + 3*referenceTail (n-1-k) k at count
  rw [Config.family,card_star _ _ _ _ (fun _ => c.outside_core),c.card_core,count,Nat.add_assoc]

/-- Long branch of Theorem У. Multiplication by two preserves half-integral gaps. -/
theorem long_stability {n k : ℕ} (hk : 1000 ≤ k) (hn : 12*k ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (outside : ¬ ContainedInCopy F c.family) :
    2*F.card + referenceTail (n-1-k) k ≤ 2*c.family.card := by
  by_contra! hnear
  obtain ⟨x,small⟩ := near_small_core hk hn c F hs hi ht (by omega)
  let G := away F x
  let V := (univ : Finset (Fin n)).erase x
  let v := n-1-k
  let T := referenceTail v k
  let C₁ := (v-1).choose (k-4)
  let Ck := (v-k).choose (k-4)
  let base := boxCount (n-1) (k-1) [k-1,k-1,k-1]
  have hv : 11*k-1 ≤ v := by dsimp [v]; omega
  have hV : V.card=n-1 := by simp [V,card_erase_of_mem]
  have outG (A) (h : A ∈ G) : x ∉ A := (mem_away.mp h).2
  have szG : (G : Set (Finset (Fin n))).Sized k := fun _ h => hs (mem_away.mp h).1
  have intG : (G : Set (Finset (Fin n))).Intersecting := fun _ h _ h' => hi (mem_away.mp h).1 (mem_away.mp h').1
  have contained := subset_star_away (x := x) (V := univ) (r := k-1) (fun _ _ => subset_univ _)
    (by rwa [show k-1+1=k by omega]) hi
  change F ⊆ star univ x (k-1) G at contained
  have upper := card_le_card contained
  rw [card_star _ _ _ _ outG] at upper
  change F.card ≤ G.card+(coversOf V (k-1) G).card at upper
  have ref := reference_card c (by omega)
  change c.family.card=6+base+3*T at ref
  change _ < 2*F.card+T at hnear
  change 10*G.card ≤ v.choose (k-4) at small
  have keep := choose_keep_half (a := v) (h := 1) (r := k-4) (by omega) (by omega) (by omega) (by omega)
  change v.choose (k-4) ≤ 2*C₁ at keep
  obtain ⟨tail,tailk⟩ := stability_tail_bounds hk hv
  change 9*C₁ ≤ T at tail
  change 100*Ck ≤ T at tailk
  obtain ⟨M,sub,crit⟩ := exists_critical_subset (coverAtLeast_away (x := x) ht)
  have sizeM : (M : Set (Finset (Fin n))).Sized k := fun _ h => szG (sub h)
  have interM : (M : Set (Finset (Fin n))).Intersecting := fun _ h _ h' => intG (sub h) (sub h')
  have support (A) (h : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,outG A (sub h)⟩
  have mono := card_le_card (coversOf_antitone (V := V) (r := k-1) sub)
  change (coversOf V (k-1) G).card ≤ (coversOf V (k-1) M).card at mono
  have box := three_block_cost (N := n-1) (by omega : 3 ≤ k)
  change boxCount (n-1) (k-1) [k,k,k] ≤ base+3*pointLoss v k at box
  obtain ⟨parts⟩ := long_three_parts V M hk (by omega) (fun _ h => sizeM h) support crit.1
    (by rw [hV]; change _ < _ + 3*pointLoss v k; omega)
  obtain ⟨p⟩ := parts.ordered
  rcases compare_critical_core_sharp x M hk hn p crit sizeM interM (fun A h => outG A (sub h)) with d | gap
  · obtain ⟨d,hx,he⟩ := d
    have core : d.core ⊆ G := he ▸ sub
    have eq : G=d.core := by
      by_contra ne
      have g := d.sharp_extra_edge_loss (by omega) G (ssubset_of_subset_of_ne core (Ne.symm ne)) szG intG
        (by simpa only [hx] using outG)
      rw [hx] at g
      change (coversOf V (k-1) G).card + boxCount (v-2) (k-3) [k-1] ≤ (coversOf V (k-1) d.core).card at g
      have loss := sharp_loss_near hk hv
      change T ≤ boxCount (v-2) (k-3) [k-1]+C₁ at loss
      have same := (d.isCopy c).card_eq
      rw [Config.family,card_star _ _ _ _ (fun _ => d.outside_core),d.card_core,hx] at same
      change 6+(coversOf V (k-1) d.core).card=c.family.card at same
      omega
    obtain ⟨σ,_,_,hp⟩ := c.exists_relabel d
    apply outside
    refine ⟨σ,?_⟩
    rw [hp,Config.family,hx,← eq]
    exact contained
  · change (coversOf V (k-1) M).card+T ≤ base+3*T+4*C₁+Ck at gap
    omega

/-- Theorem У with the manuscript's choice of branch at n=12k.
The final conjunct gives the common bound 0.0008 T. -/
theorem stability {n k : ℕ} (hk : 1000 ≤ k) (hn : 3*k-2 ≤ n)
    (c : Config (Fin n) k) (F : Family (Fin n)) (hs : (F : Set (Finset (Fin n))).Sized k)
    (hi : (F : Set (Finset (Fin n))).Intersecting) (ht : CoverAtLeast F 4)
    (outside : ¬ ContainedInCopy F c.family) :
    (if 12*k ≤ n then 2*F.card + referenceTail (n-1-k) k ≤ 2*c.family.card
     else 2500*F.card + (n-1-k).choose (k-1) ≤ 2500*c.family.card) ∧
    1250*F.card + referenceTail (n-1-k) k ≤ 1250*c.family.card := by
  split_ifs with long
  · have h := long_stability hk long c F hs hi ht outside
    exact ⟨h,by omega⟩
  · have h := linear_stability hk hn (by omega) c F hs hi ht outside
    have hl := twice_tail_le_layer (k := k) (v := n-1-k) (by omega) (by omega)
    exact ⟨h,by omega⟩

end Tau4Covering
