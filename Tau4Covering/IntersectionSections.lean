module

public import Tau4Covering.TwoIntersecting
import Mathlib.Tactic.Ring

/-! # Bounding a two-intersecting section on at least 3k−3 points -/

@[expose] public section

namespace Tau4Covering
open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- The library EKR theorem on an arbitrary finite support. -/
theorem erdos_ko_rado_on (V : Finset α) (F : Family α) {k : ℕ} (room : 2*k ≤ V.card)
    (sub : F ⊆ V.powersetCard k) (hi : IntersectsAtLeast 1 F) :
    F.card ≤ (V.card-1).choose (k-1) := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  let f : Fin V.card ↪ α := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ V))
  let G := ((univ : Finset (Fin V.card)).powersetCard k).filter (fun A => A.map f ∈ F)
  have project : G.image (·.map f) = F := by
    ext B; constructor
    · rintro h
      obtain ⟨A,hA,rfl⟩ := mem_image.mp h; exact (mem_filter.mp hA).2
    · intro h
      obtain ⟨bV,sz⟩ := mem_powersetCard.mp (sub h)
      let A := univ.filter (fun i => f i ∈ B)
      have eq : A.map f=B := by
        ext x; constructor
        · intro hx; obtain ⟨i,hi,rfl⟩ := mem_map.mp hx; exact (mem_filter.mp hi).2
        · intro hx
          obtain ⟨i,ei⟩ := e.surjective (⟨x,bV hx⟩ : ↥V)
          have eqi : f i=x := congrArg Subtype.val ei
          exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,eqi ▸ hx⟩,eqi⟩
      have card := congrArg Finset.card eq
      rw [card_map,sz] at card
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card⟩,eq ▸ h⟩,eq⟩
  have int : IntersectsAtLeast 1 G := by
    intro A ha B hb
    have h := hi _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
    rwa [← map_inter,card_map] at h
  have bound := erdos_ko_rado (intersects_one.mp int) (fun A h => (mem_powersetCard.mp (mem_filter.mp h).1).2) (by omega)
  have cnt := card_image_le (s := G) (f := (·.map f))
  rw [project] at cnt; exact cnt.trans bound

private theorem saturate_in (V : Finset α) (x : α) (hx : x ∈ V) (F : Family α) {k t : ℕ}
    (sub : F ⊆ V.powersetCard k) (inter : IntersectsAtLeast t F) :
    ∃ G : Family α, G.card=F.card ∧ G ⊆ V.powersetCard k ∧ IntersectsAtLeast t G ∧
      ∀ y ∈ V, ∀ A ∈ G, ¬moves x y G A := by
  by_cases sat : ∀ y ∈ V, ∀ A ∈ F, ¬moves x y F A
  · exact ⟨F,rfl,sub,inter,sat⟩
  · push Not at sat
    obtain ⟨y,_,A,hA,move⟩ := sat
    have dec := target_away_drops hA move
    have size := shift_size x y (fun E h => (mem_powersetCard.mp (sub h)).2)
    have inside := shift_support (fun E h => (mem_powersetCard.mp (sub h)).1) hx (j := y)
    obtain ⟨G,eq,sg,ig,done⟩ := saturate_in V x hx (shift x y F)
      (fun E h => mem_powersetCard.mpr ⟨inside E h,size h⟩) (shift_intersecting x y inter)
    exact ⟨G,eq.trans (shift_card ..),sg,ig,done⟩
termination_by (away F x).card

/-- After saturation at x a link loses one unit of intersection, while every
two edges avoiding x meet in at least one more point. -/
private theorem sections (V : Finset α) (F : Family α) {k t : ℕ} (ht : 1 ≤ t) (v : V.Nonempty)
    (sub : F ⊆ V.powersetCard k) (hi : IntersectsAtLeast t F) :
    ∃ x ∈ V, ∃ A B : Family α, F.card=A.card+B.card ∧ A ⊆ (V.erase x).powersetCard (k-1) ∧
      B ⊆ (V.erase x).powersetCard k ∧ IntersectsAtLeast (t-1) A ∧ IntersectsAtLeast (t+1) B := by
  obtain ⟨x,hx⟩ := v
  obtain ⟨G,eq,inside,inter,sat⟩ := saturate_in V x hx F sub hi
  obtain ⟨out,inc⟩ := split_support (x := x) inside
  refine ⟨x,hx,link G x,away G x,by rw [← eq,← card_away_add_link G x,Nat.add_comm],inc,out,?_,?_⟩
  · intro A hA B hB
    obtain ⟨a,gA⟩ := mem_link_iff.mp hA
    obtain ⟨_,gB⟩ := mem_link_iff.mp hB
    have i := inter _ gA _ gB
    have e : insert x A ∩ insert x B=insert x (A ∩ B) := by ext; simp; tauto
    rw [e,card_insert_of_notMem (fun h => a (mem_inter.mp h).1)] at i; omega
  · intro A hA B hB
    obtain ⟨gA,a⟩ := mem_away.mp hA
    obtain ⟨gB,b⟩ := mem_away.mp hB
    have i := inter _ gA _ gB
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<(A ∩ B).card)
    have moved : exchange x z A ∈ G := by
      by_contra ng
      exact sat z ((mem_powersetCard.mp (inside gA)).1 (mem_inter.mp hz).1) A gA ⟨a,(mem_inter.mp hz).1,ng⟩
    have price := inter _ moved _ gB
    have e : exchange x z A ∩ B = (A ∩ B).erase z := by
      rw [exchange_eq_insert a (mem_inter.mp hz).1]
      ext; simp only [mem_inter,mem_insert,mem_erase]; grind
    rw [e,card_erase_of_mem hz] at price; omega

private theorem section_prices {v k : ℕ} (hk : 7 ≤ k) (room : 3*k-3 ≤ v) :
    (v-4).choose (k-3)+(v-3).choose (k-4)+(v-2).choose (k-4) ≤ (v-3).choose (k-2) := by
  let a := v-3
  let r := k-2
  let U := a.choose r
  let P := (v-4).choose (k-3)
  let Q := a.choose (k-4)
  let R := (v-2).choose (k-4)
  have first := Nat.add_one_mul_choose_eq (v-4) (k-3)
  rw [show v-4+1=a by dsimp [a]; omega,show k-3+1=r by dsimp [r]; omega] at first
  change a*P=U*r at first
  have f : 3*P ≤ U := by
    apply Nat.le_of_mul_le_mul_right (c := r) _ (by dsimp [r]; omega)
    rw [← first,show 3*P*r=(3*r)*P by ring]
    exact Nat.mul_le_mul_right _ (by dsimp [a,r]; omega)
  have climb {j : ℕ} (h : j+1 ≤ r) : 2*a.choose j ≤ a.choose (j+1) := by
    apply Nat.le_of_mul_le_mul_right (c := j+1) _ (by omega)
    rw [Nat.choose_succ_right_eq,show 2*a.choose j*(j+1)=a.choose j*(2*(j+1)) by ring]
    exact Nat.mul_le_mul_left _ (by dsimp [a,r] at *; omega)
  have c₁ := climb (j := k-4) (by dsimp [r]; omega)
  have c₂ := climb (j := k-3) (by dsimp [r]; omega)
  have c₃ := climb (j := k-5) (by dsimp [r]; omega)
  rw [show k-4+1=k-3 by omega] at c₁
  rw [show k-3+1=r by dsimp [r]; omega] at c₂
  rw [show k-5+1=k-4 by omega] at c₃
  have pas := Nat.choose_succ_succ' a (k-5)
  rw [show a+1=v-2 by dsimp [a]; omega,show k-5+1=k-4 by omega] at pas
  change P+Q+R ≤ U
  change R=_+Q at pas
  change 2*Q ≤ _ at c₁
  change _ ≤ U at c₂
  change _ ≤ Q at c₃
  omega

/-- A two-intersecting core fits inside the first two relevant colex layers.
Three successive one-point decompositions suffice at N≥3k−3. -/
theorem two_section_cap (V : Finset α) (F : Family α) {k : ℕ} (hk : 7 ≤ k) (room : 3*k-3 ≤ V.card)
    (sub : F ⊆ V.powersetCard k) (hi : IntersectsAtLeast 2 F) :
    F.card ≤ (V.card-2).choose (k-2)+(V.card-3).choose (k-2) := by
  obtain ⟨x,hx,A,B,eq,aV,bV,iA,iB⟩ := sections V F (by decide : 1 ≤ 2) (card_pos.mp (by omega)) sub hi
  have vx := card_erase_of_mem hx
  obtain ⟨y,hy,C,D,eqB,cV,dV,iC,iD⟩ := sections (V.erase x) B (by decide : 1 ≤ 3) (card_pos.mp (by omega)) bV iB
  have vy := card_erase_of_mem hy
  obtain ⟨z,hz,E,H,eqC,eV,hV,iE,iH⟩ := sections ((V.erase x).erase y) C (by decide : 1 ≤ 2)
    (card_pos.mp (by omega)) cV iC
  have vz := card_erase_of_mem hz
  have boundA := erdos_ko_rado_on _ A (by omega) aV iA
  have boundE := erdos_ko_rado_on _ E (by omega) eV iE
  have boundD := intersecting_rank_bound (by decide : 1 ≤ 4) _ D (by omega : 4 ≤ k) (by omega)
    (fun _ h => (mem_powersetCard.mp (dV h)).2) (fun _ h => (mem_powersetCard.mp (dV h)).1) iD
  have boundH := intersecting_rank_bound (by decide : 1 ≤ 3) _ H (by omega : 3 ≤ k-1) (by omega)
    (fun _ h => (mem_powersetCard.mp (hV h)).2) (fun _ h => (mem_powersetCard.mp (hV h)).1) iH
  rw [vz,vy,vx] at boundE boundH
  rw [vy,vx] at boundD
  rw [vx] at boundA
  simp only [Nat.sub_sub,Nat.reduceAdd] at boundA boundE boundH boundD
  have price := section_prices hk room
  omega

end Tau4Covering
