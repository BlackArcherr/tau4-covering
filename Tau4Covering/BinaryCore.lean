module

public import Tau4Covering.HalfGround
public import Tau4Covering.StarCentre
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # The binary projective construction in Proposition Г.2

In characteristic two each nonzero vector specifies a projective point.
The columns indexed by nonzero vectors are the complements of hyperplanes.
Using all vectors for intermediate counts also includes one empty column;
this column is deleted before realizing the core. -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

private abbrev Binary (t : ℕ) := Fin t → ZMod 2

private def dot {t} (a z : Binary t) : ZMod 2 := ∑ i, a i*z i

private theorem dot_add {t} (a b z : Binary t) : dot (a+b) z = dot a z + dot b z := by
  simp [dot,add_mul,sum_add_distrib]

private theorem dot_add_right {t} (a b z : Binary t) : dot a (b+z) = dot a b + dot a z := by
  simp [dot,mul_add,sum_add_distrib]

private theorem dot_one {t} {a : Binary t} (ha : a ≠ 0) : ∃ z, dot a z=1 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! h; exact ha (funext h)
  let z (j : Fin t) : ZMod 2 := if i=j then 1 else 0
  have one : ∀ x : ZMod 2, x ≠ 0 → x=1 := by decide
  refine ⟨z,?_⟩
  have e (j) : a j*z j = if i=j then a i else 0 := by by_cases h : i=j <;> simp [z,h]
  simp [dot,e,one _ hi]

private def oddRows {t} (a : Binary t) := univ.filter (fun z : Binary t => dot a z=1)

private theorem binary_card (t : ℕ) : Fintype.card (Binary t) = 2^t := by
  simp [Binary,Fintype.card_pi,ZMod.card]

private theorem odd_half {t} (ht : 1 ≤ t) (a : Binary t) (ha : a ≠ 0) :
    (oddRows a).card=2^(t-1) := by
  obtain ⟨b,hb⟩ := dot_one ha
  have flip : ∀ q : ZMod 2, q+1=1 ↔ q ≠ 1 := by decide
  have twice : ∀ q : ZMod 2, q+q=0 := by decide
  let L := (univ : Finset (Binary t)).filter (fun z => dot a z ≠ 1)
  have f : L.image (fun z => z+b) = oddRows a := by
    ext z; simp only [mem_image,oddRows,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨x,h,rfl⟩; rw [dot_add_right,hb]; exact (flip _).mpr (mem_filter.mp h).2
    · intro h
      have bb : b+b=0 := funext (fun i => twice (b i))
      refine ⟨z+b,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [add_assoc,bb,add_zero]⟩
      rw [dot_add_right,hb]; exact fun he => (flip _).mp he h
  have count := card_filter_add_card_filter_not (s := (univ : Finset (Binary t))) (fun z => dot a z=1)
  change (oddRows a).card+L.card=_ at count
  rw [card_univ,binary_card,show (2:ℕ)^t=2^(t-1)*2 by rw [← pow_succ]; congr 1; omega] at count
  have h := congrArg Finset.card f
  rw [card_image_of_injective _ (fun x y e => add_right_cancel e)] at h
  omega

private theorem odd_inter {t} (ht : 2 ≤ t) (a b : Binary t) (ha : a≠0) (hb : b≠0) (ne : a≠b) :
    (oddRows a ∩ oddRows b).card=2^(t-2) := by
  have xor : ∀ x y : ZMod 2, x+y=1 ↔ (x=1 ∧ y≠1) ∨ (y=1 ∧ x≠1) := by decide
  have zero : ∀ x y : ZMod 2, x+y=0 → x=y := by decide
  have nz : a+b ≠ 0 := by
    intro h; exact ne (funext (fun i => zero _ _ (congrFun h i)))
  have eq : oddRows (a+b)=(oddRows a \ oddRows b) ∪ (oddRows b \ oddRows a) := by
    ext z; simp [oddRows,dot_add,xor]
  have h := odd_half (by omega) (a+b) nz
  rw [eq,card_union_of_disjoint] at h
  · have h₁ := card_sdiff_add_card_inter (oddRows a) (oddRows b)
    have h₂ := card_sdiff_add_card_inter (oddRows b) (oddRows a)
    rw [inter_comm (oddRows b)] at h₂
    rw [odd_half (by omega) _ ha] at h₁
    rw [odd_half (by omega) _ hb] at h₂
    have e : (2:ℕ)^(t-1)=2^(t-2)*2 := by rw [← pow_succ]; congr 1; omega
    omega
  · exact disjoint_left.mpr (fun z ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1)

/-- Fewer than t binary linear forms have a common nonzero zero. -/
private theorem binary_annihilator {t} (D : Finset (Binary t)) (small : D.card<t) :
    ∃ a : Binary t, a≠0 ∧ ∀ z ∈ D, dot a z=0 := by
  let f (a : Binary t) (z : ↥D) := dot a z.val
  have clash : ¬ Function.Injective f := by
    intro inj
    have h := Fintype.card_le_of_injective f inj
    rw [binary_card,Fintype.card_fun,ZMod.card,Fintype.card_coe] at h
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) small)) h
  unfold Function.Injective at clash; push Not at clash
  obtain ⟨a,b,eq,ne⟩ := clash
  have zero : ∀ x y : ZMod 2, x+y=0 ↔ x=y := by decide
  refine ⟨a+b,fun he => ne (funext (fun i => (zero _ _).mp (congrFun he i))),?_⟩
  intro z hz
  exact (dot_add a b z).trans ((zero _ _).mpr (congrFun eq ⟨z,hz⟩))


/-- Proposition Г.2. The support size, number of rows, uniformity, covering
threshold and every pair distance are proved for the binary construction. -/
theorem projective_core {β : Type*} [DecidableEq β] (V : Finset β) {t k : ℕ}
    (ht : 3 ≤ t) (hk : 2^t ≤ k) (div : 2^(t-1) ∣ k) (room : 2*k ≤ V.card) :
    ∃ G : Family β, G.card=2^t-1 ∧ (∀ A ∈ G, A ⊆ V) ∧ (G : Set (Finset β)).Sized k ∧
      (G : Set (Finset β)).Intersecting ∧ CoverAtLeast G t ∧
      (G.biUnion id).card=(2^t-1)*(k/2^(t-1)) ∧ (G.biUnion id).card<2*k ∧
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → 2*distance A B=k := by
  obtain ⟨q,repr⟩ := div
  have powA : (2:ℕ)^t=2^(t-1)*2 := by rw [← pow_succ]; congr 1; omega
  have powB : (2:ℕ)^(t-1)=2^(t-2)*2 := by rw [← pow_succ]; congr 1; omega
  have qpos : 0<q := by by_contra! h; rw [Nat.eq_zero_of_le_zero h,Nat.mul_zero] at repr; have := Nat.pow_pos (by decide : 0<2) (n := t); omega
  have denpos : 0 < (2:ℕ)^(t-1) := Nat.pow_pos (by decide)
  have sizeW : Fintype.card (Binary t × Fin q) ≤ Fintype.card ↥V := by
    rw [Fintype.card_prod,binary_card,Fintype.card_fin,Fintype.card_coe,powA]
    rw [repr] at room
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using room
  obtain ⟨e⟩ : Nonempty ((Binary t × Fin q) ↪ ↥V) := Function.Embedding.nonempty_iff_card_le.mpr sizeW
  let f := e.trans (Function.Embedding.subtype (· ∈ V))
  let row (a : Binary t) := ((oddRows a) ×ˢ (univ : Finset (Fin q))).map f
  let L := (univ : Finset (Binary t)).erase 0
  let G := L.image row
  have member (a : Binary t) (ha : a≠0) : row a ∈ G := mem_image_of_mem row (mem_erase.mpr ⟨ha,mem_univ _⟩)
  have lc : L.card=2^t-1 := by rw [show L.card=_ from card_erase_of_mem (mem_univ (0 : Binary t)),card_univ,binary_card]
  have size (a : Binary t) (ha : a≠0) : (row a).card=k := by simp [row,odd_half (by omega) a ha,repr]
  have inter {a b : Binary t} (ha : a≠0) (hb : b≠0) (ne : a≠b) :
      (row a ∩ row b).card=2^(t-2)*q := by
    have eq : row a ∩ row b = ((oddRows a ∩ oddRows b) ×ˢ (univ : Finset (Fin q))).map f := by
      unfold row; rw [← map_inter]; congr 1; ext z; simp
    rw [eq,card_map,card_product,card_univ,Fintype.card_fin,odd_inter (by omega) a b ha hb ne]
  have half : k=2*(2^(t-2)*q) := by rw [repr,powB]; ring
  have positive : 0 < 2^(t-2)*q := Nat.mul_pos (Nat.pow_pos (by decide)) qpos
  have inj : Set.InjOn row L := by
    intro a ha b hb eq
    by_contra ne
    have h := inter (mem_erase.mp ha).1 (mem_erase.mp hb).1 ne
    rw [eq,inter_self,size b (mem_erase.mp hb).1] at h; omega
  have rowsize : G.card=2^t-1 := (card_image_of_injOn inj).trans lc
  have support : G.biUnion id = (L ×ˢ (univ : Finset (Fin q))).map f := by
    ext x
    constructor
    · intro h
      obtain ⟨A,hA,hx⟩ := mem_biUnion.mp h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      have odd := (mem_filter.mp (mem_product.mp hz).1).2
      have nz : z.1 ≠ 0 := by intro he; exact (by decide : (0 : ZMod 2) ≠ 1) (by simpa [he,dot] using odd)
      exact mem_map_of_mem _ (mem_product.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,mem_univ _⟩)
    · intro h; obtain ⟨z,hz,rfl⟩ := mem_map.mp h
      obtain ⟨a,odd⟩ := dot_one (mem_erase.mp (mem_product.mp hz).1).1
      have nz : a≠0 := by intro he; exact (by decide : (0 : ZMod 2) ≠ 1) (by simpa [he,dot] using odd)
      have comm : dot a z.1=dot z.1 a := sum_congr rfl (fun _ _ => mul_comm ..)
      exact mem_biUnion.mpr ⟨row a,member a nz,mem_map_of_mem _ (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,comm.trans odd⟩,mem_univ _⟩)⟩
  have supportCard : (G.biUnion id).card=(2^t-1)*q := by rw [support,card_map,card_product,lc,card_univ,Fintype.card_fin]
  refine ⟨G,rowsize,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A h x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp h
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx; exact (e z).property
  · intro A h; obtain ⟨a,ha,rfl⟩ := mem_image.mp h; exact size a (mem_erase.mp ha).1
  · intro A hA B hB
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    apply not_disjoint_iff_nonempty_inter.mpr; apply card_pos.mp
    by_cases ne : a=b
    · rw [ne,inter_self,size b (mem_erase.mp hb).1]; omega
    · rwa [inter (mem_erase.mp ha).1 (mem_erase.mp hb).1 ne]
  · intro D cov; by_contra! small
    let P := (univ : Finset (Binary t × Fin q)).filter (fun z => f z ∈ D)
    let T := P.image Prod.fst
    have sub : P.map f ⊆ D := fun x hx => by obtain ⟨z,hz,rfl⟩ := mem_map.mp hx; exact (mem_filter.mp hz).2
    have bound := card_le_card sub; rw [card_map] at bound
    have smallT : T.card<t := (card_image_le.trans bound).trans_lt small
    obtain ⟨a,nz,zero⟩ := binary_annihilator T smallT
    obtain ⟨x,hxD,hx⟩ := cov _ (member a nz)
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    have odd := (mem_filter.mp (mem_product.mp hz).1).2
    have zT : z.1 ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hxD⟩)
    exact (by decide : (0 : ZMod 2) ≠ 1) ((zero z.1 zT).symm.trans odd)
  · rwa [repr,Nat.mul_div_cancel_left _ denpos]
  · rw [supportCard,repr,powA]
    have hh := Nat.mul_lt_mul_of_pos_right (show 2^(t-1)*2-1 < 2^(t-1)*2 by omega) qpos
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh
  · intro A hA B hB ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
    have h := card_sdiff_add_card_inter (row b) (row a)
    rw [inter (mem_erase.mp hb).1 (mem_erase.mp ha).1 (fun e => ne (e ▸ rfl)),size b (mem_erase.mp hb).1] at h
    change 2*((row b) \ (row a)).card=k
    omega

end Tau4Covering
