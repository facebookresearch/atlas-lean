/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Nearest disagreement patterns of binary split rotations -/

@[expose] public section
namespace QuadFlip
open Finset

/-- **A rotation changes total parity exactly when the four triangular split charges sum to one
modulo two.**
Each of the two bracketings of three consecutive pieces contributes two splits;
passing to their parity difference uses all four triples of its four boundaries.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary bracketings. The split-charge rotation observation is local. Defined here. -/
def odd {I : Type*} [DecidableEq I] (f : Finset I → ZMod 2) (Q : Finset I) :=
  (∑ i ∈ Q,f (Q.erase i))≠0

/-- **A split-toll difference on a rotation is exactly its four-face discrepancy.**
The two triples through one diagonal give one bracketing's charge and the two
through the other give the alternative. Boundary names occur in word order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary bracketings. The parity comparison is local. Proved here. -/
theorem split {I : Type*} [LinearOrder I] (f : Finset I → ZMod 2) (a b c d : I)
    (ab : a < b) (bc : b < c) (cd : c < d) : odd f {a,b,c,d} ↔
      f {a,b,c}+f {a,c,d}≠f {a,b,d}+f {b,c,d} := by
  have ac:=ab.trans bc; have bd:=bc.trans cd; have ad:=ac.trans cd
  have erase {u v : I} (s : Finset I) (ne : u≠v) : (insert u s).erase v=insert u (s.erase v) := by
    ext i; simp only [mem_erase,mem_insert]; grind
  have parity (x y z w : ZMod 2) : x+y+z+w≠0 ↔ w+y≠z+x := by decide +revert
  simpa [odd,sum_insert,ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne,erase,add_comm,add_left_comm,
    add_assoc] using parity (f {b,c,d}) (f {a,c,d}) (f {a,b,d}) (f {a,b,c})

private theorem repair {I : Type*} [DecidableEq I] (f : Finset I → ZMod 2) (Q : Finset I)
    (bad : odd f Q) (x : I) (out : x ∉ Q) : ∃ i ∈ Q,odd f (insert x (Q.erase i)) := by
  let U:=insert x Q
  let t := fun i j => if i=j then 0 else f ((U.erase i).erase j)
  have row i (im : i ∈ U) : (∑ j ∈ U.erase i,f ((U.erase i).erase j))=∑ j ∈ U,t i j := by
    have z : (∑ j ∈ U.erase i,t i j)=∑ j ∈ U.erase i,f ((U.erase i).erase j) := by
      apply sum_congr rfl; intro j jm; simp [t,Ne.symm (mem_erase.mp jm).1]
    rw [←z,←sum_erase_add U (t i) im]; simp [t]
  have cancel : (∑ p ∈ U ×ˢ U,t p.1 p.2)=0 := by
    refine sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _; rcases p with ⟨i,j⟩; change t i j+t j i=0
      have e : (U.erase i).erase j=(U.erase j).erase i := by ext z; simp [and_left_comm]
      by_cases h : i=j; · simp [t,h]
      simp only [t,h,Ne.symm h,ite_false,e]; exact CharTwo.add_self_eq_zero _
    · intro p _ nz eq; have h:=congrArg Prod.fst eq; rcases p with ⟨i,j⟩
      dsimp at h; simp [t,h] at nz
    · intro p m; exact mem_product.mpr (mem_product.mp m).symm
    · intro p _; rfl
  rw [sum_product] at cancel
  have total : (∑ i ∈ U,∑ j ∈ U.erase i,f ((U.erase i).erase j))=0 :=
    (sum_congr rfl row).trans cancel
  by_contra! no; dsimp [U] at total; rw [sum_insert out,erase_insert out] at total
  have z : (∑ i ∈ Q,∑ j ∈ (insert x Q).erase i,f (((insert x Q).erase i).erase j))=0 := by
    apply sum_eq_zero; intro i im; have ne : i≠x := fun e => out (e ▸ im)
    have eq : (insert x Q).erase i=insert x (Q.erase i) := by ext t; simp; grind
    rw [eq]; exact not_not.mp (no i im)
  rw [z,add_zero] at total; exact bad total

/-- **For at least four boundary names, the minimum nonzero number of altered rotation reports is
three below the boundary count.**
For a finite name set and any split-charge discrepancy with a nonempty rotation signature, all but
three of the boundary names are needed in the support count. At the lower bound
the changed quadruples are *exactly* the extensions of one fixed triple. Every
such pattern is realized by changing the charge on that triple alone. This
classifies the nearest signatures without claiming that individual split charges
can be recovered uniquely from rotations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
binary forks. The minimum support and equality classification are local. Proved here. -/
theorem nearest {I : Type*} [Fintype I] [DecidableEq I] (f : Finset I → ZMod 2) :
    let all := (univ : Finset I).powersetCard 4
    let F := all.filter (fun Q => (∑ i ∈ Q,f (Q.erase i))≠0)
    (F.Nonempty → Fintype.card I≤F.card+3 ∧ (Fintype.card I=F.card+3 →
      ∃ T : Finset I,T.card=3 ∧ F=all.filter (T⊆·))) ∧
      ∀ T : Finset I,T.card=3 → (all.filter (T⊆·)).card+3=Fintype.card I ∧
        ∀ Q ∈ all,odd (fun U => if U=T then 1 else 0) Q ↔ T⊆Q := by
  classical
  intro all F
  have size {Q} (m : Q ∈ all) : Q.card=4 := (mem_powersetCard.mp m).2
  have extSize {Q : Finset I} (h : Q.card=4) : Q ∈ all := mem_powersetCard.mpr ⟨subset_univ _,h⟩
  constructor
  · rintro ⟨Q,qm⟩; have four:=size (mem_filter.mp qm).1; have qb:=(mem_filter.mp qm).2
    have get z (out : z ∉ Q) := repair f Q qb z out
    have non : Q.Nonempty := card_pos.mp (by omega); let q:=non.choose
    let missing := fun z => if h : z ∉ Q then (get z h).choose else q
    have removed z (out : z ∉ Q) : missing z ∈ Q ∧ odd f (insert z (Q.erase (missing z))) := by
      simpa [missing,out] using (get z out).choose_spec
    let G := fun z => insert z (Q.erase (missing z))
    have outside z (out : z ∉ Q) i (im : i ∈ G z) (om : i ∉ Q) : i=z := by
      rcases mem_insert.mp im with e|e
      · exact e
      · exact False.elim (om (mem_erase.mp e).2)
    have own z : z ∈ G z := mem_insert_self ..
    have gm z (out : z ∉ Q) : G z ∈ F := by
      have h:=removed z out; apply mem_filter.mpr; refine ⟨extSize ?_,h.2⟩
      dsimp [G]; have o : z ∉ Q.erase (missing z) := fun m => out (mem_erase.mp m).2
      rw [card_insert_of_notMem o,card_erase_of_mem h.1,four]
    let image:=Qᶜ.image G
    have inj : Set.InjOn G ↑Qᶜ := by
      intro i im j jm e; exact outside j (mem_compl.mp jm) i (e ▸ own i) (mem_compl.mp im)
    have card := card_image_of_injOn inj
    have nq : Q ∉ image := by
      rintro m; obtain ⟨z,zm,eq⟩:=mem_image.mp m
      exact (mem_compl.mp zm) (eq ▸ own z)
    have sub : insert Q image⊆F := insert_subset qm (by
      rintro _ m; obtain ⟨z,zm,rfl⟩:=mem_image.mp m; exact gm z (mem_compl.mp zm))
    have len:=card_compl_add_card Q; have num : (insert Q image).card+3=Fintype.card I := by
      rw [card_insert_of_notMem nq]; change (Qᶜ.image G).card+1+3=_; omega
    refine ⟨by have :=card_le_card sub; omega,?_⟩; intro tight
    have eq := eq_of_subset_of_card_le sub (by omega)
    have classify {Z} (m : Z ∈ F) (x : I) (xm : x ∈ Z) (xout : x ∉ Q) : Z=G x := by
      rw [←eq] at m; rcases mem_insert.mp m with rfl|m; · contradiction
      obtain ⟨z,zm,rfl⟩:=mem_image.mp m; rw [outside _ (mem_compl.mp zm) x xm xout]
    have agree x y (xo : x ∉ Q) (yo : y ∉ Q) : missing x=missing y := by
      by_cases e : x=y; · exact congrArg missing e
      have yg : y ∉ G x := fun h => e (outside x xo y h yo).symm
      have hx:=gm x xo; obtain ⟨i,im,h⟩:=repair f (G x) (mem_filter.mp hx).2 y yg
      let W:=insert y ((G x).erase i)
      have sz : W.card=4 := by
        dsimp [W]; rw [card_insert_of_notMem (fun m => yg (mem_erase.mp m).2),card_erase_of_mem im,
          size (mem_filter.mp hx).1]
      have result := classify (Z:=W) (mem_filter.mpr ⟨extSize sz,h⟩) y (mem_insert_self ..) yo
      by_contra no
      have m : missing x ∈ G y := mem_insert_of_mem (mem_erase.mpr ⟨no,(removed x xo).1⟩)
      rw [←result] at m; rcases mem_insert.mp m with a|a
      · exact yo (a ▸ (removed x xo).1)
      · rcases mem_insert.mp (mem_erase.mp a).2 with b|b
        · exact xo (b ▸ (removed x xo).1)
        · exact (mem_erase.mp b).1 rfl
    let key := if h : Qᶜ.Nonempty then missing h.choose else q
    have km : key ∈ Q := by
      dsimp [key]; split_ifs with h
      · exact (removed _ (mem_compl.mp h.choose_spec)).1
      · exact non.choose_spec
    have fixed z (out : z ∉ Q) : key=missing z := by
      have h : Qᶜ.Nonempty := ⟨z,mem_compl.mpr out⟩
      simp [key,h,agree _ _ (mem_compl.mp h.choose_spec) out]
    let T:=Q.erase key; refine ⟨T,by rw [show T=Q.erase key by rfl,card_erase_of_mem km,four],?_⟩
    ext Z; constructor
    · intro zm; have za:=(mem_filter.mp zm).1; rw [←eq] at zm
      refine mem_filter.mpr ⟨za,?_⟩; rcases mem_insert.mp zm with rfl|other; · exact erase_subset ..
      obtain ⟨z,zo,rfl⟩:=mem_image.mp other; dsimp [T,G]; rw [fixed _ (mem_compl.mp zo)]
      exact subset_insert ..
    · intro zm; obtain ⟨za,subT⟩:=mem_filter.mp zm; by_cases same : Z=Q; · exact same ▸ qm
      obtain ⟨z,zz,zo⟩ : ∃ z ∈ Z,z ∉ Q := by
        by_contra! h; exact same (eq_of_subset_of_card_le h (by rw [size za,four]))
      have subG : G z⊆Z := by dsimp [G]; rw [←fixed _ zo]; exact insert_subset zz subT
      have e:=eq_of_subset_of_card_le subG (by rw [size za,size (mem_filter.mp (gm z zo)).1])
      exact e ▸ gm z zo
  · intro T three
    have fill (Q : Finset I) (four : Q.card=4) (sub : T⊆Q) : ∃ x ∉ T,insert x T=Q :=
      exists_eq_insert_iff.mpr ⟨sub,by omega⟩
    let G:=fun x => insert x T
    have image : all.filter (T⊆·)=Tᶜ.image G := by
      ext Q; constructor
      · intro h; obtain ⟨a,sub⟩:=mem_filter.mp h; obtain ⟨x,xo,eq⟩:=fill Q (size a) sub
        exact mem_image.mpr ⟨x,mem_compl.mpr xo,eq⟩
      · rintro h; obtain ⟨x,xo,rfl⟩:=mem_image.mp h
        exact mem_filter.mpr ⟨extSize (by
          dsimp [G]; rw [card_insert_of_notMem (mem_compl.mp xo),three]),
          subset_insert ..⟩
    have inj : Set.InjOn G ↑Tᶜ := by
      intro i im j jm eq; have h : i ∈ G j := eq ▸ mem_insert_self i T
      exact (mem_insert.mp h).resolve_right (mem_compl.mp im)
    constructor; · rw [image,card_image_of_injOn inj]; have :=card_compl_add_card T; omega
    intro Q qa; constructor
    · intro hit; by_contra no; apply hit; apply sum_eq_zero; intro i _
      simp [show Q.erase i≠T from fun e => no (e ▸ erase_subset ..)]
    · intro sub; obtain ⟨x,xo,rfl⟩:=fill Q (size qa) sub; dsimp [odd]
      rw [sum_insert xo,erase_insert xo]
      have z : (∑ i ∈ T,if (insert x T).erase i=T then (1:ZMod 2) else 0)=0 := by
        apply sum_eq_zero; intro i im
        have eq : (insert x T).erase i≠T := fun e => notMem_erase i _ (e ▸ im); simp [eq]
      rw [z]; simp

end QuadFlip
