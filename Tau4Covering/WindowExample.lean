module

public import Tau4Covering.WindowDesigns

/-! # The additive sharpness example at n=2k+1 (Proposition В.5) -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

theorem window_seven_example {k n : ℕ} (hk : 13 ≤ k) (hn : n=2*k+1) :
    ∃ F : Family (Fin n), (F : Set (Finset (Fin n))).Sized k ∧ (F : Set (Finset (Fin n))).Intersecting ∧
      CoverAtLeast F 4 ∧ (¬∃ H, F ⊆ H ∧ SixCompletion k H) ∧
      F.card+6*k+(k-2)=(2*k).choose (k-1)+6 := by
  let x : Fin n := ⟨0,by omega⟩
  let V := (univ : Finset (Fin n)).erase x
  have v : V.card=2*k := by simp [V,card_erase_of_mem,hn]
  let b := 2-k%2
  let a := (k-3*b)/2
  have repr : 3*b+2*a=k := by dsimp [a,b]; omega
  have bpos : 0<b := by dsimp [b]; omega
  have ab : 2 ≤ a+b := by dsimp [a,b]; omega
  obtain ⟨G,six,sub,size,hi,ht,_,spectrum⟩ := window_design V v.ge repr bpos
  obtain ⟨A,hA⟩ := card_pos.mp (by omega : 0<G.card)
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [size hA]; omega : 0<A.card)
  obtain ⟨q,hq⟩ := sdiff_nonempty_of_card_lt_card (show A.card<V.card by rw [size hA,v]; omega)
  obtain ⟨qV,qA⟩ := mem_sdiff.mp hq
  let B := insert q (A.erase p)
  let M := insert B G
  let F := star univ x (k-1) M
  have bv : B ⊆ V := insert_subset qV ((erase_subset ..).trans (sub A hA))
  have bs : B.card=k := by
    rw [show B.card=_ from card_insert_of_notMem (fun h => qA (mem_erase.mp h).2),
      card_erase_of_mem hp,size hA]; omega
  have db : distance A B=1 := by
    have e : B \ A={q} := by ext z; simp [B]; grind
    simp [distance,e]
  have far (E : Finset (Fin n)) (h : E ∈ G) (ne : E≠A) : 2 ≤ distance B E := by
    have dist := six_edge_distance (s := 0) V G (by omega) sub size hi ht six hA h (Ne.symm ne)
    have tri : distance A E ≤ distance A B+distance B E := by
      have inc : E \ A ⊆ (B \ A) ∪ (E \ B) := by intro z hz; grind
      exact (card_le_card inc).trans (card_union_le ..)
    omega
  have ne : B≠A := fun eq => by simp [eq,distance] at db
  have outside : B ∉ G := by intro h; have bad := far B h ne; simp [distance] at bad
  have seven : M.card=7 := by rw [show M.card=_ from card_insert_of_notMem outside,six]
  have msub (E) (h : E ∈ M) : E ⊆ V := by rcases mem_insert.mp h with rfl|h; exacts [bv,sub _ h]
  have msize : (M : Set (Finset (Fin n))).Sized k := by
    intro E h; rcases mem_insert.mp h with rfl|h; exacts [bs,size h]
  have hits (E : Finset (Fin n)) (h : E ∈ G) : ¬Disjoint B E := by
    have two : 2 ≤ (A ∩ E).card := by
      by_cases eq : A=E
      · rw [← eq,inter_self,size hA]; omega
      · rcases spectrum.2 _ hA _ h eq with h|h <;> omega
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<((A ∩ E).erase p).card from
      (by have := pred_card_le_card_erase (s := A ∩ E) (a := p); omega))
    obtain ⟨np,hz⟩ := mem_erase.mp hz
    obtain ⟨ha,he⟩ := mem_inter.mp hz
    exact not_disjoint_iff.mpr ⟨z,mem_insert_of_mem (mem_erase.mpr ⟨np,ha⟩),he⟩
  have intM : (M : Set (Finset (Fin n))).Intersecting := by
    intro C hc D hd
    rcases mem_insert.mp hc with rfl|hc <;> rcases mem_insert.mp hd with rfl|hd
    · exact not_disjoint_iff.mpr ⟨q,mem_insert_self ..,mem_insert_self ..⟩
    · exact hits _ hd
    · exact fun d => hits _ hc d.symm
    · exact hi hc hd
  let T (E : Finset (Fin n)) := (V \ E).powersetCard (k-1)
  have bin : k.choose (k-1)=k := by rw [Nat.choose_symm_of_eq_add (b := 1) (by omega),Nat.choose_one_right]
  have lossG := six_misses_exact V G (s := 0) (by omega) (by omega) sub size hi ht six
  rw [v,show 2*k-k=k by omega,bin] at lossG
  have overlap : T B ∩ misses V (k-1) G=T B ∩ T A := by
    rw [misses_eq_biUnion]
    ext P; constructor
    · intro h
      obtain ⟨hb,hrest⟩ := mem_inter.mp h
      obtain ⟨E,hE,he⟩ := mem_biUnion.mp hrest
      by_cases eq : E=A
      · exact mem_inter.mpr ⟨hb,eq ▸ he⟩
      have pair := avoiding_pair_card (k-1) bv (sub E hE)
      have fd := far E hE eq
      change 2 ≤ (E \ B).card at fd
      rw [v,bs,Nat.choose_eq_zero_of_lt (by omega : 2*k-k-(E \ B).card < k-1)] at pair
      have pos := card_pos.mpr ⟨P,mem_inter.mpr ⟨hb,he⟩⟩
      change 0<(T B ∩ T E).card at pos
      change (T B ∩ T E).card=0 at pair; omega
    · intro h; exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_biUnion.mpr ⟨A,hA,(mem_inter.mp h).2⟩⟩
  have o := avoiding_pair_card (k-1) (sub A hA) bv
  change (T A ∩ T B).card=(V.card-A.card-distance A B).choose (k-1) at o
  rw [db,v,size hA,show 2*k-k-1=k-1 by omega,Nat.choose_self,inter_comm] at o
  have eq : misses V (k-1) M=T B ∪ misses V (k-1) G := by simp [misses_eq_biUnion,M,T]
  have cnt := card_union_add_card_inter (T B) (misses V (k-1) G)
  have bcount : (T B).card=k := by change ((V \ B).powersetCard (k-1)).card=_; rw [card_powersetCard,card_sdiff_of_subset bv,v,bs,show 2*k-k=k by omega,bin]
  rw [← eq,overlap,o,bcount,lossG] at cnt
  have full := card_star univ x (k-1) M (fun E h => (subset_erase.mp (msub E h)).2)
  change F.card=M.card+(coversOf V (k-1) M).card at full; rw [seven] at full
  have total := covers_add_misses V (k-1) M; rw [v] at total
  have card : F.card+7*k=(2*k).choose (k-1)+8 := by omega
  have r : k-1+1=k := by omega
  refine ⟨F,?_,intersecting_star intM,?_,?_,by omega⟩
  · have h := sized_star (x := x) (V := univ) (r := k-1) (G := M) (by rwa [r])
    change (F : Set (Finset (Fin n))).Sized (k-1+1) at h; rwa [r] at h
  · apply coverAtLeast_star msub (fun E h => by rw [msize h]; omega) (by omega) _
      (fun D h => ht D (fun E hE => h _ (mem_insert_of_mem hE)))
    simp only [card_univ,Fintype.card_fin]; omega
  · rintro ⟨H,inc,y,J,sixJ,subJ,_,_,_,rfl⟩
    have bound := card_le_card (away_mono inc y)
    rw [away_star _ _ _ _ (fun E h => (subset_erase.mp (subJ E h)).2),sixJ] at bound
    by_cases eq : y=x
    · rw [eq,show away F x=M from away_star _ _ _ _ (fun E h => (subset_erase.mp (msub E h)).2),seven] at bound
      omega
    have upper := offcentre_bound x y eq M (by omega : 2 ≤ k)
    change F.card ≤ (away F y).card+M.card+(n-2).choose (k-2) at upper
    rw [seven] at upper
    have top := window_top_gap (s := 0) (k := k) (by omega)
    simp only [Nat.add_zero,bin] at top
    have big := Nat.mul_pos (by omega : 0<2*k+1) (by omega : 0<k)
    have cost := (Nat.mul_le_mul_right k (by omega : 10 ≤ (2*k+1)*k*20)).trans_lt top
    have pas := Nat.choose_succ_succ' (n-2) (k-2)
    rw [show n-2+1=2*k by omega,show k-2+1=k-1 by omega] at pas
    rw [show 2*k-1=n-2 by omega] at cost; omega

end Tau4Covering
