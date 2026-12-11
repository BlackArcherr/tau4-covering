module

public import Tau4Covering.SmallRankMargins

/-! # The entire linear range of the computational extension, by 59 rational bounds -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private theorem linear_small_classify {n k : ℕ} (hk : 100 ≤ k) (lo : 3*k-2 ≤ n) (hi : 10*n ≤ 47*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) (big : c.family.card ≤ F.card) :
    IsCopy F c.family := by
  let b := n-1-k
  let r := k-1
  let U := b.choose r
  let W := (b-1).choose (r-1)
  let E₂ := (b-2).choose (r-2)
  let E₃ := (b-3).choose (r-3)
  let g := (n-k+7).choose 8
  obtain ⟨x,sm⟩ := small_rank_core hk lo (by omega) c F sz inter big
  change (away F x).card<g at sm
  obtain ⟨M,sub,crit,rank,intM,budget⟩ := competitive_critical_core c (by omega) F sz inter cov big x
  let V := (univ : Finset (Fin n)).erase x
  let L (S : Family (Fin n)) := (misses V r S).card
  let star (S : Family (Fin n)) := S.card=3 ∧ k ≤ (heart V S).card+1
  have v : V.card=n-1 := by simp [V,card_erase_of_mem]
  have hout (A) (h : A ∈ M) : x ∉ A := (mem_away.mp (sub h)).2
  have inside (A) (h : A ∈ M) : A ⊆ V := subset_erase.mpr ⟨subset_univ _,hout _ h⟩
  have ref := c.misses_upper (by omega)
  change (misses (univ.erase c.center) r c.core).card ≤ 3*(U+W) at ref
  have cnt := covers_add_misses V r M
  rw [v] at cnt
  have cnt₀ := covers_add_misses (univ.erase c.center) r c.core
  simp only [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at cnt₀
  change 6+(coversOf (univ.erase c.center) r c.core).card ≤ (away F x).card+(coversOf V r M).card at budget
  have maxL : L M < 3*(U+W)+g := by change (misses V r M).card < 3*(U+W)+g; omega
  obtain ⟨poly,extra,_⟩ := small_rank_cut hk lo (by omega : n ≤ 5*k)
  obtain ⟨m,D,_,dpos,cut,empty,cross,ranks,five,two,three⟩ := small_rank_margins hk lo hi poly.le
  change 3*(U+W)+g ≤ m*E₂ at cut
  change D*(3*(U+W)+g) ≤ D*U+k*(U-(b-D).choose r) at empty
  change g+(m-1).choose 2*(b-(D+1)).choose r ≤ E₃ at cross
  change E₃ ≤ E₂ at ranks
  change 3*W+E₃ ≤ 2*U at five
  change W+E₃ ≤ U at two
  change 2*W+E₃ ≤ U+E₂ at three
  have pr := crit.count_private (V := V) (r := r) inside (fun _ h => rank h) (by omega) (by dsimp [r]; omega)
  rw [v] at pr
  change M.card*E₂ ≤ L M at pr
  have few : M.card<m := by
    by_contra! h
    have := Nat.mul_le_mul_right E₂ h; omega
  obtain ⟨C,union,dis,linked,sep⟩ := exists_clusters M D rank
  have incl (S) (hs : S ∈ C) : S ⊆ M := fun E h => union ▸ mem_biUnion.mpr ⟨S,hs,h⟩
  have pairBound := cluster_loss_pairs (V := V) (r := r) C ((b-(D+1)).choose r) dis (by
    intro S hs T ht ne A ha B hb
    have h := sep T ht S hs ne.symm B hb A ha
    rw [avoiding_pair_card _ (inside _ (incl _ hs ha)) (inside _ (incl _ ht hb)),v,rank (incl _ hs ha)]
    exact Nat.choose_le_choose _ (by change b-(B \ A).card ≤ _; omega))
  rw [union] at pairBound
  have combin := Nat.mul_le_mul_right ((b-(D+1)).choose r) (Nat.choose_le_choose 2 (show M.card ≤ m-1 by omega))
  change (∑ S ∈ C, L S) ≤ L M+_ at pairBound
  have budget' : (∑ S ∈ C, L S) < 3*U+3*W+E₃ := by omega
  have hearts (S : Family (Fin n)) (h : S ∈ C) : (heart V S).Nonempty := by
    by_contra! no
    have h₀ := (linked _ h).heart_loss (r := r) (by dsimp [r]; omega)
      (fun A ha => inside _ (incl _ h ha)) (fun A ha => rank (incl _ h ha))
    rw [no,card_empty,Nat.sub_zero,v] at h₀
    change D*U+k*(U-(b-D).choose r) ≤ D*L S at h₀
    have mL : L S ≤ L M := card_le_card (misses_mono (incl _ h))
    have cheap := Nat.mul_lt_mul_of_pos_left (mL.trans_lt maxL) dpos
    omega
  have p (S) (h : S ∈ C) : ClusterPrices S M.card (L S) U W E₂ E₃ (star S) :=
    cluster_prices_general (by omega) lo x M S intM crit rank hout (incl _ h) (linked _ h).nonempty
  have lower := cluster_count_of_hearts V C (union.symm ▸ crit.1) hearts
  have upper : C.card ≤ 4 := by
    by_contra! h
    have cost := sum_le_sum (s := C) (fun S h => (p S h).base)
    rw [sum_const_nat (fun _ _ => rfl)] at cost
    have := Nat.mul_le_mul_right U (show 5 ≤ C.card by omega); omega
  have nonempty (S) (h : S ∈ C) := card_pos.mpr (linked _ h).nonempty
  have cards := card_biUnion dis
  rw [union] at cards
  have config : ∃ d : Config (Fin n) k, d.center=x ∧ d.core=M := by
    rcases (by omega : C.card=3 ∨ C.card=4) with h|h
    · obtain ⟨S,T,R,hEq,hST,hSR,hTR,sortS,sortT⟩ := sorted_clusters_three C h
      subst C
      have ns : S ∉ ({T,R} : Finset _) := by simp [hST,hSR]
      have nt : T ∉ ({R} : Finset _) := by simp [hTR]
      simp only [sum_insert ns,sum_insert nt,sum_singleton,id_eq] at cards budget'
      have he : S ∪ T ∪ R=M := by simpa [union_assoc] using union
      have iM : ((S ∪ T ∪ R : Family (Fin n)) : Set (Finset (Fin n))).Intersecting := he ▸ intM
      have cM : Critical (S ∪ T ∪ R) 3 := he ▸ crit
      have szM (A) (ha : A ∈ S ∪ T ∪ R) : A.card=k := rank (he ▸ ha)
      have vM (A) (ha : A ∈ S ∪ T ∪ R) : A ⊆ V := inside _ (he ▸ ha)
      have sing := not_two_singletons iM cM.1 (hearts R (by simp)) vM
      have stars := not_single_two_stars (by omega : 2 ≤ k) S T R iM cM.1 szM vM hearts
      obtain ⟨s,t,r₀⟩ := prices_three_of_slacks S T R M.card U W E₂ E₃ (L S) (L T) (L R)
        (star S) (star T) (star R) (p S (by simp)) (p T (by simp)) (p R (by simp))
        (nonempty S (by simp)) sortS sortT (by simpa [Nat.add_assoc] using cards) sing stars (by omega) (by omega)
      obtain ⟨d,hx,hd⟩ := unit_pairs_core x S T R iM cM szM (fun A ha => hout _ (he ▸ ha)) hearts s t r₀
      exact ⟨d,hx,hd.trans he⟩
    · obtain ⟨A,B,S,T,hEq,ha,hb,hst,o₁,o₂,o₃⟩ := sorted_clusters_four C h
      subst C
      have ns : S ∉ ({T} : Finset _) := by simp [hst]
      simp only [sum_insert ha,sum_insert hb,sum_insert ns,sum_singleton,id_eq] at cards budget'
      exfalso
      exact prices_four_of_slacks A B S T M.card U W E₂ E₃ (L A) (L B) (L S) (L T) (star A) (star B) (star S) (star T)
        (p A (by simp)) (p B (by simp)) (p S (by simp)) (p T (by simp)) (by simpa [Nat.add_assoc] using cards)
        (at_least_five intM crit.1) o₁ o₂ o₃ (by omega) (by omega) (by omega)
  obtain ⟨d,hx,he⟩ := config
  have copy := d.isCopy c
  have core : d.core ⊆ away F d.center := by rwa [hx,he]
  have eq := eq_of_core_contains d (by omega) F sz inter (copy.card_eq.trans_le big) core
    (by rw [hx]; change g < _ at extra; omega)
  exact eq ▸ copy

/-- Linear branch of the archived extension. This result has no finite upper
bound on k and avoids enumerating (k,n) pairs. -/
theorem small_rank_linear_extremal {n k : ℕ} (hk : 100 ≤ k) (lo : 3*k-2 ≤ n) (hi : 10*n ≤ 47*k)
    (c : Config (Fin n) k) (F : Family (Fin n)) (sz : (F : Set (Finset (Fin n))).Sized k)
    (inter : (F : Set (Finset (Fin n))).Intersecting) (cov : CoverAtLeast F 4) :
    F.card ≤ c.family.card ∧ (F.card=c.family.card ↔ IsCopy F c.family) := by
  by_cases big : c.family.card ≤ F.card
  · have h := linear_small_classify hk lo hi c F sz inter cov big
    exact ⟨h.card_eq.le,fun _ => h,IsCopy.card_eq⟩
  · exact ⟨by omega,fun he => False.elim (by omega),IsCopy.card_eq⟩

end Tau4Covering
