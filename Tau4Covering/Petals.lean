module

public import Tau4Covering.Critical

/-! # Three classes with one-point petals (Lemmas 6.5 and B.11) -/

@[expose] public section

namespace Tau4Covering

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Edges obtained by adjoining one petal to the fixed base. -/
def petalEdges (X P : Finset α) : Family α := P.image (fun a => insert a X)

private def Cross (X Y P Q : Finset α) : Prop :=
  ∀ a ∈ P, ∀ b ∈ Q, a ∈ Y ∨ b ∈ X ∨ a = b

omit [DecidableEq α] in
private theorem Cross.symm {X Y P Q : Finset α} (h : Cross X Y P Q) : Cross Y X Q P := by
  unfold Cross at *; grind

private theorem cross_of_intersecting {X Y P Q : Finset α} {M : Family α}
    (hi : (M : Set (Finset α)).Intersecting) (hx : petalEdges X P ⊆ M)
    (hy : petalEdges Y Q ⊆ M) (hdis : Disjoint X Y) : Cross X Y P Q := by
  intro a ha b hb
  obtain ⟨z, hza, hzb⟩ := not_disjoint_iff.mp
    (hi (hx (mem_image_of_mem _ ha)) (hy (mem_image_of_mem _ hb)))
  rcases mem_insert.mp hza with rfl | hxz <;> rcases mem_insert.mp hzb with rfl | hyz
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl hyz
  · exact Or.inr (Or.inl hxz)
  · exact False.elim (disjoint_left.mp hdis hxz hyz)

omit [DecidableEq α] in
private theorem Cross.force {X Y P Q : Finset α} (h : Cross X Y P Q)
    (hp : 2 ≤ P.card) (hd : Disjoint P Y) : Q ⊆ X := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hp
  intro z hz
  have ha' := (h _ ha _ hz).resolve_left (disjoint_left.mp hd ha)
  have hb' := (h _ hb _ hz).resolve_left (disjoint_left.mp hd hb)
  grind

omit [DecidableEq α] in
private theorem cycle_of_full {X Y Z P Q R : Finset α} (yz : Disjoint Y Z) (xy : Disjoint X Y)
    (xz : Cross X Z P R) (zy : Cross Z Y R Q) (hp : 2 ≤ P.card) (hr : 2 ≤ R.card)
    (h : P ⊆ Y) : Q ⊆ Z ∧ R ⊆ X := by
  have hR := xz.force hp (yz.mono_left h)
  exact ⟨zy.force hr (xy.mono_left hR), hR⟩

private theorem Cross.exception {X Y P Q : Finset α} (h : Cross X Y P Q)
    (hp : ¬ P ⊆ Y) (hq : ¬ Q ⊆ X) :
    ∃ w, P ⊆ insert w Y ∧ Q ⊆ insert w X := by
  obtain ⟨a, ha, haY⟩ := not_subset.mp hp
  obtain ⟨b, hb, hbX⟩ := not_subset.mp hq
  have hab := ((h a ha b hb).resolve_left haY).resolve_left hbX
  subst b
  refine ⟨a, ?_, ?_⟩
  · intro p hP
    have := h p hP a hb
    grind
  · intro q hQ
    have := (h a ha q hQ).resolve_left haY
    grind

private theorem two_exceptions {S B C : Finset α} {u v : α} (hs : 2 ≤ S.card)
    (d : Disjoint B C) (h : S ⊆ insert u B) (h' : S ⊆ insert v C) :
    S = {u,v} ∧ u ∈ C ∧ v ∈ B := by
  have sub : S ⊆ {u,v} := by
    intro z hz
    have h₁ := mem_insert.mp (h hz)
    have h₂ := mem_insert.mp (h' hz)
    have hh : z ∈ B → z ∉ C := fun hz => disjoint_left.mp d hz
    simp only [mem_insert, mem_singleton]; grind
  have eq := eq_of_subset_of_card_le sub (card_le_two.trans hs)
  have ne : u ≠ v := by
    rintro rfl; simp [eq] at hs
  have hu : u ∈ S := eq ▸ mem_insert_self ..
  have hv : v ∈ S := eq ▸ mem_insert_of_mem (mem_singleton_self _)
  exact ⟨eq, (mem_insert.mp (h' hu)).resolve_left ne, (mem_insert.mp (h hv)).resolve_left ne.symm⟩

private theorem petal_orientation {X Y Z P Q R : Finset α}
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (pq : Cross X Y P Q) (qr : Cross Y Z Q R) (rp : Cross Z X R P)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) (hr : 2 ≤ R.card)
    (ht : CoverAtLeast (petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R) 3) :
    (P ⊆ Y ∧ Q ⊆ Z ∧ R ⊆ X) ∨ (P ⊆ Z ∧ R ⊆ Y ∧ Q ⊆ X) := by
  have cycP := cycle_of_full yz xy rp.symm qr.symm hp hr
  have cycQ := cycle_of_full zx yz pq.symm rp.symm hq hp
  have cycR := cycle_of_full xy zx qr.symm pq.symm hr hq
  have revP := cycle_of_full yz.symm zx.symm pq qr hp hq
  have revQ := cycle_of_full zx.symm xy.symm qr rp hq hr
  have revR := cycle_of_full xy.symm yz.symm rp pq hr hp
  by_contra hn
  have hpy : ¬ P ⊆ Y := fun h => hn (.inl ⟨h, cycP h⟩)
  have hpz : ¬ P ⊆ Z := fun h => hn (.inr ⟨h, revP h⟩)
  have hqz : ¬ Q ⊆ Z := fun h => hpy (cycQ h).2
  have hqx : ¬ Q ⊆ X := fun h => hpz (revQ h).1
  have hrx : ¬ R ⊆ X := fun h => hpy (cycR h).1
  have hry : ¬ R ⊆ Y := fun h => hpz (revR h).2
  obtain ⟨u, hPu, hQu⟩ := pq.exception hpy hqx
  obtain ⟨v, hPv, _⟩ := rp.symm.exception hpz hrx
  obtain ⟨w, hQw, _⟩ := qr.exception hqz hry
  have ⟨_, huZ, _⟩ := two_exceptions hp yz hPu hPv
  have ⟨hQ, _, hwX⟩ := two_exceptions hq zx.symm hQu hQw
  have cover : Covers (petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R) {u,w} := by
    intro A hA
    simp only [mem_union, petalEdges, mem_image] at hA
    rcases hA with ((⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨a, _, rfl⟩)
    · exact ⟨w, by simp, mem_insert_of_mem hwX⟩
    · exact ⟨a, hQ ▸ ha, mem_insert_self ..⟩
    · exact ⟨u, by simp, mem_insert_of_mem huZ⟩
  have := ht _ cover
  have := card_le_two (a := u) (b := w)
  omega

private theorem critical_eq {M S : Family α} {t : ℕ} (hm : Critical M t)
    (hs : S ⊆ M) (ht : CoverAtLeast S t) : S = M := by
  apply Finset.Subset.antisymm hs
  intro A hA
  by_contra h
  have h' : S ⊆ M.erase A := subset_erase.mpr ⟨hs, h⟩
  exact hm.2 A hA (fun D hcov => ht D (fun E he => hcov E (h' he)))

private theorem config_of_cycle {k : ℕ} (x : α) (X Y Z P Q R : Finset α)
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (sx : X.card = k-1) (sy : Y.card = k-1) (sz : Z.card = k-1)
    (hox : x ∉ X) (hoy : x ∉ Y) (hoz : x ∉ Z)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) (hr : 2 ≤ R.card)
    (hP : P ⊆ Y) (hQ : Q ⊆ Z) (hR : R ⊆ X)
    (hc : Critical (petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R) 3) :
    ∃ d : Config α k, d.center = x ∧ d.core = petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R := by
  obtain ⟨p, hp₁, p', hp₂, hpp⟩ := one_lt_card.mp hp
  obtain ⟨q, hq₁, q', hq₂, hqq⟩ := one_lt_card.mp hq
  obtain ⟨r, hr₁, r', hr₂, hrr⟩ := one_lt_card.mp hr
  let d : Config α k := ⟨x, ⟨X,r,r',hR hr₁,hR hr₂,hrr⟩, ⟨Y,p,p',hP hp₁,hP hp₂,hpp⟩,
    ⟨Z,q,q',hQ hq₁,hQ hq₂,hqq⟩, xy,yz,zx, ⟨hox,hoy,hoz⟩, ⟨sx,sy,sz⟩⟩
  refine ⟨d, rfl, critical_eq hc ?_ d.core_coverAtLeast⟩
  have pair (B : Finset α) {S : Finset α} {a b : α} (ha : a ∈ S) (hb : b ∈ S) :
      {insert a B, insert b B} ⊆ petalEdges B S :=
    insert_subset (mem_image_of_mem _ ha) (singleton_subset_iff.mpr (mem_image_of_mem _ hb))
  exact union_subset_union (union_subset_union (pair X hp₁ hp₂) (pair Y hq₁ hq₂)) (pair Z hr₁ hr₂)

/-- A critical core formed by three classes with disjoint (k-1)-bases and
at least two one-point petals per base is the FOT core, up to cyclic orientation. -/
theorem classify_singleton_petals {k : ℕ} (x : α) (X Y Z P Q R : Finset α)
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (sx : X.card = k-1) (sy : Y.card = k-1) (sz : Z.card = k-1)
    (hox : x ∉ X) (hoy : x ∉ Y) (hoz : x ∉ Z)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) (hr : 2 ≤ R.card)
    (hi : ((petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R : Family α) : Set (Finset α)).Intersecting)
    (hc : Critical (petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R) 3) :
    ∃ d : Config α k, d.center = x ∧ d.core = petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R := by
  have iX : petalEdges X P ⊆ petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R :=
    subset_union_left.trans subset_union_left
  have iY : petalEdges Y Q ⊆ petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R :=
    subset_union_right.trans subset_union_left
  have iZ : petalEdges Z R ⊆ petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R := subset_union_right
  obtain hh | hh := petal_orientation xy yz zx (cross_of_intersecting hi iX iY xy)
    (cross_of_intersecting hi iY iZ yz) (cross_of_intersecting hi iZ iX zx) hp hq hr hc.1
  · exact config_of_cycle _ _ _ _ _ _ _ xy yz zx sx sy sz hox hoy hoz hp hq hr hh.1 hh.2.1 hh.2.2 hc
  · have eq : petalEdges X P ∪ petalEdges Z R ∪ petalEdges Y Q =
              petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z R := by ac_rfl
    simpa only [eq] using config_of_cycle x X Z Y P R Q zx.symm yz.symm xy.symm sx sz sy
      hox hoz hoy hp hr hq hh.1 hh.2.1 hh.2.2 (eq.symm ▸ hc)

/-- A singleton edge and two disjoint-base classes of one-point petals cannot
form an intersecting family with covering number three when the singleton
misses both bases. Regard the singleton as its own base augmented by any of
its points and apply the orientation argument. -/
theorem no_single_and_two_petals (X Y Z P Q : Finset α)
    (xy : Disjoint X Y) (yz : Disjoint Y Z) (zx : Disjoint Z X)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card) (hz : 2 ≤ Z.card)
    (hi : ((petalEdges X P ∪ petalEdges Y Q ∪ {Z} : Family α) : Set (Finset α)).Intersecting)
    (ht : CoverAtLeast (petalEdges X P ∪ petalEdges Y Q ∪ {Z}) 3) : False := by
  have he : petalEdges Z Z = {Z} := by
    ext A
    simp only [petalEdges,mem_image,mem_singleton]
    constructor
    · rintro ⟨z,hz,rfl⟩; exact insert_eq_of_mem hz
    · intro hA; subst A
      obtain ⟨z,h⟩ := card_pos.mp (by omega : 0 < Z.card)
      exact ⟨z,h,insert_eq_of_mem h⟩
  let M := petalEdges X P ∪ petalEdges Y Q ∪ petalEdges Z Z
  have iX : petalEdges X P ⊆ M := subset_union_left.trans subset_union_left
  have iY : petalEdges Y Q ⊆ M := subset_union_right.trans subset_union_left
  have iZ : petalEdges Z Z ⊆ M := subset_union_right
  have hI : (M : Set (Finset α)).Intersecting := by simpa [M,he] using hi
  obtain h | h := petal_orientation xy yz zx (cross_of_intersecting hI iX iY xy)
    (cross_of_intersecting hI iY iZ yz) (cross_of_intersecting hI iZ iX zx)
    hp hq hz (by rwa [he])
  · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < Z.card)
    exact disjoint_left.mp zx hz (h.2.2 hz)
  · obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < Z.card)
    exact disjoint_left.mp yz (h.2.1 hz) hz

end Tau4Covering
