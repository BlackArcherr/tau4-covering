module

public import Tau4Covering.NineStructure

/-! # Relabelling the two possible maximum fans on nine points -/

@[expose] public section

namespace Tau4Covering.Nine
open Finset
open scoped Classical

def firstThree : Edge := {0,1,2}
def outsideFour : Edge := {3,4,5,6}
def standardPetals (p : ℕ) : Edge := if p=3 then {3,4,5} else outsideFour

private theorem matching_partition {T P R T' P' R' : Edge} (ds : Disjoint T P ∧ Disjoint T R ∧ Disjoint P R)
    (dt : Disjoint T' P' ∧ Disjoint T' R' ∧ Disjoint P' R')
    (sizes : T.card=T'.card ∧ P.card=P'.card ∧ R.card=R'.card) :
    ∃ e : Equiv.Perm Point, T.map e.toEmbedding=T' ∧ P.map e.toEmbedding=P' ∧ R.map e.toEmbedding=R' := by
  let word (A B C : Edge) := A.toList++(B.toList++C.toList)
  have simple (A B C : Edge) (h : Disjoint A B ∧ Disjoint A C ∧ Disjoint B C) : (word A B C).Nodup := by
    simp only [word,List.nodup_append,List.mem_append,mem_toList,nodup_toList,true_and]
    have a := disjoint_left.mp h.1; have b := disjoint_left.mp h.2.1; have c := disjoint_left.mp h.2.2
    grind
  let l := word T P R; let s := word T' P' R'
  have len : l.length=s.length := by simp [l,s,word,sizes.1,sizes.2.1,sizes.2.2]
  obtain ⟨e,acts⟩ := Equiv.Perm.exists_extending_pair l.get (s.get ∘ Fin.cast len)
    (simple _ _ _ ds).injective_get ((simple _ _ _ dt).injective_get.comp (finCongr len).injective)
  have eq : l.map e=s := List.ext_getElem (by simp [len]) (by intro i hi hj; simpa using acts ⟨i,by simpa using hi⟩)
  simp only [l,s,word,List.map_append] at eq
  have a := List.append_inj eq (by simp [sizes.1])
  have b := List.append_inj a.2 (by simp [sizes.2.1])
  have lift (A B : Edge) (h : A.toList.map e=B.toList) : A.map e.toEmbedding=B := by
    ext x
    have m : x ∈ A.toList.map e ↔ x ∈ B.toList := h ▸ Iff.rfl
    simp only [List.mem_map,mem_toList] at m
    rw [← m,mem_map]; rfl
  exact ⟨e,lift _ _ a.1,lift _ _ b.1,lift _ _ b.2⟩

private theorem relabel_ok (e : Equiv.Perm Point) {F : Family Point} (h : FourAdmissible 9 F) :
    FourAdmissible 9 (relabel e F) := by
  refine ⟨?_,?_,?_⟩
  · intro E he; obtain ⟨A,ha,rfl⟩ := mem_image.mp he; rw [card_map,h.1 ha]
  · intro A hA B hB; obtain ⟨C,hC,rfl⟩ := mem_image.mp hA; obtain ⟨D,hD,rfl⟩ := mem_image.mp hB
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (h.2.1 hC hD)
    exact not_disjoint_iff.mpr ⟨e x,mem_map_of_mem _ hx,mem_map_of_mem _ hy⟩
  · intro D cov
    let T := D.map e.symm.toEmbedding
    have m : T.map e.toEmbedding=D := by ext x; simp [T,mem_map_equiv]
    have cut := h.2.2 T ((covers_relabel e F T).mp (m ▸ cov))
    simpa [T] using cut

private theorem degree_map (F : Family Point) (e : Equiv.Perm Point) (T : Edge) :
    degree (relabel e F) (T.map e.toEmbedding)=degree F T := by
  have eq : (relabel e F).filter (T.map e.toEmbedding ⊆ ·) = relabel e (F.filter (T ⊆ ·)) := by
    ext D
    let A := D.map e.symm.toEmbedding
    have d : A.map e.toEmbedding=D := by ext x; simp [A,mem_map_equiv]
    rw [← d,mem_filter,mem_relabel,mem_relabel,mem_filter]
    simp
  rw [degree,eq,card_relabel]; rfl

/-- Each counterexample gives one in a prescribed coordinate system. The model
contains only a degree cap, the standard petals and the disjoint four-edge. -/
theorem normalize (F : Family Point) (h : FourAdmissible 9 F) (big : 42≤F.card) :
    ∃ p : ℕ, (p=3 ∨ p=4) ∧ ∃ G : Family Point, FourAdmissible 9 G ∧ 42≤G.card ∧
      (∀ a ∈ standardPetals p, insert a firstThree ∈ G) ∧ outsideFour ∈ G ∧
      (∀ T ∈ triples, degree G T≤p) := by
  obtain ⟨T,ht,E,hE,dis,sub,cases,cap⟩ := maximal_fan F h big
  let P := fan F T; let p := P.card; let R := E \ P
  change p=3 ∨ p=4 at cases
  have sd : Disjoint T P ∧ Disjoint T R ∧ Disjoint P R :=
    ⟨dis.mono_right sub,dis.mono_right sdiff_subset,disjoint_sdiff⟩
  have target : Disjoint firstThree (standardPetals p) ∧ Disjoint firstThree (outsideFour \ standardPetals p) ∧
      Disjoint (standardPetals p) (outsideFour \ standardPetals p) := by rcases cases with hp|hp <;> rw [hp] <;> decide
  have st : T.card=firstThree.card := (mem_powersetCard.mp ht).2.trans (by decide)
  have sp : P.card=(standardPetals p).card := by change p=_; rcases cases with hp|hp <;> rw [hp] <;> decide
  have cr := card_sdiff_add_card_eq_card sub
  change R.card+p=E.card at cr; rw [h.1 hE] at cr
  have sr : R.card=(outsideFour \ standardPetals p).card := by
    rcases cases with hp|hp <;> rw [hp] at cr ⊢
    · have : (outsideFour \ standardPetals 3).card=1 := by decide
      omega
    · have : (outsideFour \ standardPetals 4).card=0 := by decide
      omega
  obtain ⟨e,t,pmap,r⟩ := matching_partition sd target ⟨st,sp,sr⟩
  let G := relabel e F
  refine ⟨p,cases,G,relabel_ok e h,by simpa [G] using big,?_,?_,?_⟩
  · intro a ha; rw [← pmap] at ha
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    have ok : insert z T ∈ F := (mem_filter.mp hz).2
    have mapped := (mem_relabel (e := e) (F := F)).2 ok
    simpa [map_insert,t,G] using mapped
  · have eq : E=P ∪ R := (union_sdiff_of_subset sub).symm
    have incl : standardPetals p ⊆ outsideFour := by rcases cases with hp|hp <;> rw [hp] <;> decide
    have mapped := (mem_relabel (e := e) (F := F)).2 hE
    rwa [eq,map_union,pmap,r,union_sdiff_of_subset incl] at mapped
  · intro A ha
    let S := A.map e.symm.toEmbedding
    have eq : S.map e.toEmbedding=A := by ext x; simp [S,mem_map_equiv]
    have sz : S ∈ triples := mem_powersetCard.mpr ⟨subset_univ _,by simpa [S] using (mem_powersetCard.mp ha).2⟩
    rw [← eq,degree_map]; exact cap S sz

end Tau4Covering.Nine
