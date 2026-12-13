/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Pair omissions under private sorting fees -/

@[expose] public section
namespace OmissionSort
open Finset

/-- **A deletion bill counts the inversions left after removing all the specified names.**
The reference word contains every name exactly once, in increasing order.
Assign each name a distinct target rank and omit a set of positions. In the
remaining word each pair whose relative order changes contributes one.
Indirect fees do not enter this integer-valued part of a sorting bill.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The charged omission experiment is local. Defined here. -/
def bill {I : Type*} [Fintype I] [LinearOrder I] (r : I → Nat) (D : Finset I) : ℚ :=
  ∑ i ∈ univ \ D, ∑ j ∈ univ \ D, if i < j ∧ r j < r i then 1 else 0

private def mark {I : Type*} [LinearOrder I] (r : I → Nat) (i j : I) : ℚ :=
  if (i < j ∧ r j < r i) ∨ (j < i ∧ r i < r j) then 1 else 0
private theorem sym {I : Type*} [LinearOrder I] (r : I → Nat) (i j : I) :
    mark r i j=mark r j i := by simp only [mark,or_comm]

private theorem splitMark {I : Type*} [LinearOrder I] (r : I → Nat) (i j : I) :
    mark r i j=(if i < j ∧ r j < r i then (1:ℚ) else 0)+(if j < i ∧ r i < r j then 1 else 0) := by
  by_cases h : i < j
  · simp [mark,h,h.not_gt]
  · simp [mark,h]

private theorem remove {I : Type*} [Fintype I] [LinearOrder I] (r : I → Nat) (D : Finset I) :
    let deg:=fun i => ∑ j,mark r i j
    let withinD:=∑ i ∈ D,∑ j ∈ D,if i < j ∧ r j < r i then (1:ℚ) else 0
    bill r D=bill r ∅-(∑ i ∈ D,deg i)+withinD := by
  classical
  let f:=fun i j : I => if i < j ∧ r j < r i then (1:ℚ) else 0
  have m i j : mark r i j=f i j+f j i := splitMark r i j
  let T:=univ \ D
  have partition (g : I → ℚ) : (∑ i ∈ T,g i)+(∑ i ∈ D,g i)=∑ i,g i := sum_sdiff (subset_univ _)
  have row i : (∑ j,f i j)=(∑ j ∈ T,f i j)+(∑ j ∈ D,f i j) := (partition _).symm
  have all : (∑ i, ∑ j,f i j)=
      ((∑ i ∈ T,∑ j ∈ T,f i j)+(∑ i ∈ T,∑ j ∈ D,f i j))+
        ((∑ i ∈ D,∑ j ∈ T,f i j)+(∑ i ∈ D,∑ j ∈ D,f i j)) := by
    rw [←partition (fun i => ∑ j,f i j)]; simp_rw [row,sum_add_distrib]
  have incident : (∑ i ∈ D,∑ j,mark r i j)=
      ((∑ i ∈ D,∑ j ∈ T,f i j)+(∑ i ∈ D,∑ j ∈ D,f i j))+
      ((∑ i ∈ T,∑ j ∈ D,f i j)+(∑ i ∈ D,∑ j ∈ D,f i j)) := by
    simp_rw [m,sum_add_distrib]; rw [sum_comm (f:=fun i j => f j i)]; simp_rw [row]
    rw [sum_add_distrib,←partition (fun j => ∑ i ∈ D,f j i)]
  dsimp only [bill]; rw [sdiff_empty]; change _=(∑ i,∑ j,f i j)-_+_
  linarith only [incident,all]

/-- **Pair-deletion sorting bills lose exactly a mask-incidence additive table.**
On a finite linearly ordered roster, omit each two distinct names in turn.
One unknown rational offset and an arbitrary rational fee per omitted name
are shared across the bills. The reference order can imitate the target
rank table exactly when, on distinct names, the unordered inversion mark
is the sum of one rational potential at each endpoint. Conversely any such
potential gives fees imitating every pair bill. The diagonal is not read.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed positions. The omission-fee test is local. Proved here. -/
theorem fee {I : Type*} [Fintype I] [LinearOrder I] (r : I → Nat) :
    (∃ b : ℚ, ∃ h : I → ℚ,∀ i j,i≠j → bill r {i,j}=b+h i+h j) ↔
    ∃ a : I → ℚ,∀ i j,i≠j →
      (if (i < j ∧ r j < r i) ∨ (j < i ∧ r i < r j) then (1:ℚ) else 0)=a i+a j := by
  let d:=fun i => ∑ j,mark r i j
  have pair i j (ne : i≠j) : bill r {i,j}=bill r ∅-d i-d j+mark r i j := by
    have h:=remove r {i,j}
    simp only [sum_pair ne,lt_irrefl,false_and,ite_false,zero_add,add_zero] at h
    rw [h,splitMark]; dsimp only [d]; ring
  constructor
  · rintro ⟨b,h,all⟩; refine ⟨fun i => h i+d i+(b-bill r ∅)/2,?_⟩
    intro i j ne; change mark r i j=_; linarith [pair i j ne,all i j ne]
  · rintro ⟨a,all⟩; refine ⟨bill r ∅,fun i => a i-d i,?_⟩
    intro i j ne; have h : mark r i j=a i+a j := all i j ne; rw [pair i j ne,h]; ring

private theorem shape {I : Type*} [Fintype I] [DecidableEq I] (room : 4 ≤ Fintype.card I)
    (a : I → ℚ) (bit : ∀ i j, i ≠ j → a i + a j = 0 ∨ a i + a j = 1) :
    (∃ b : ℚ,(b=0 ∨ b=1) ∧ ∀ i j,i≠j → a i+a j=b) ∨
    ∃ v : I, ∃ b : ℚ,(b=0 ∨ b=1) ∧ ∀ i j,i≠j → a i+a j=if i=v ∨ j=v then 1-b else b := by
  classical
  by_cases const : ∀ i j,a i=a j
  · obtain ⟨i,im⟩:=Finset.card_pos.mp (show 0<(univ:Finset I).card by simp; omega)
    obtain ⟨j,jm⟩:=Finset.card_pos.mp (show 0<((univ:Finset I).erase i).card by simp; omega)
    have ne:=(mem_erase.mp jm).1
    exact Or.inl ⟨a j+a i,bit j i ne,fun x y _ => by rw [const x j,const y i]⟩
  push Not at const; obtain ⟨x,y,diff⟩:=const; have xy : x≠y := fun e => diff (congrArg a e)
  let T:=(univ.erase x).erase y; have sz : 2≤T.card := by
    have m : y ∈ (univ:Finset I).erase x := mem_erase.mpr ⟨xy.symm,mem_univ _⟩
    dsimp [T]; rw [card_erase_of_mem m,card_erase_of_mem (mem_univ x),card_univ]; omega
  obtain ⟨S,sub,ss⟩:=exists_subset_card_eq (s:=T) (n:=2) sz
  obtain ⟨u,v,uv,e⟩:=card_eq_two.mp ss
  have om k (m : k ∈ S) : k≠x ∧ k≠y :=
    ⟨(mem_erase.mp (mem_erase.mp (sub m)).2).1,(mem_erase.mp (sub m)).1⟩
  have uo:=om u (by rw [e]; simp); have vo:=om v (by rw [e]; simp)
  have outside k (kx : k≠x) (ky : k≠y) : a k=a u := by
    rcases bit x k kx.symm with h|h <;> rcases bit y k ky.symm with j|j <;>
      rcases bit x u uo.1.symm with q|q <;> rcases bit y u uo.2.symm with p|p <;> grind
  have same:=outside v vo.1 vo.2; have bb:=bit u v uv; rw [same] at bb
  have solve (x y : ℚ) (diff : x≠y) (hx : x+a u=0 ∨ x+a u=1) (hy : y+a u=0 ∨ y+a u=1)
      (both : x+y=0 ∨ x+y=1) :
      (x=a u ∧ y+a u=1-(a u+a u)) ∨ (y=a u ∧ x+a u=1-(a u+a u)) := by grind
  obtain (⟨hx,hy⟩|⟨hy,hx⟩):=solve _ _ diff (bit x u uo.1.symm) (bit y u uo.2.symm) (bit x y xy)
  · right; refine ⟨y,a u+a u,bb,?_⟩; intro i j ne
    have w k (nk : k≠y) : a k=a u := by
      by_cases t : k=x
      · simpa [t] using hx
      · exact outside k t nk
    by_cases iy : i=y <;> by_cases jy : j=y <;> simp_all; linarith
  · right; refine ⟨x,a u+a u,bb,?_⟩; intro i j ne
    have w k (nk : k≠x) : a k=a u := by
      by_cases t : k=y
      · simpa [t] using hy
      · exact outside k nk t
    by_cases ix : i=x <;> by_cases jx : j=x <;> simp_all; linarith

/-- **Only constant inversion patterns or an extreme star can hide behind pair-deletion fees.**
On a finite linearly ordered set of at least four names, the reference order
is compared with a target with distinct natural ranks. Pair-deletion inversion
bills use one freely fitted rational offset and one fee per omitted name.
They all fit precisely when either every comparison is kept or every comparison
is reversed, possibly toggling all comparisons incident with one reference
extreme. The exceptional name must be first or last. Thus moving an extreme
to the opposite end, optionally followed by full reversal, is the only
nonconstant possibility. The assertion includes the converse for each shape.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
ordered words. The extreme-star alias classification is local. Proved here. -/
theorem orders {I : Type*} [Fintype I] [LinearOrder I] (room : 4 ≤ Fintype.card I)
    (r : I → Nat) (inj : Function.Injective r) :
    let fits := ∃ b : ℚ, ∃ h : I → ℚ, ∀ i j, i ≠ j → bill r {i,j}=b+h i+h j
    let before := fun (rev : Bool) (i j : I) => if rev then r j < r i else r i < r j
    fits ↔ (∃ rev,∀ i j,i < j → before rev i j) ∨
      ∃ v : I, ((∀ i,v ≤ i) ∨ ∀ i,i ≤ v) ∧ ∃ rev,∀ i j,i < j →
        (before rev i j ↔ i ≠ v ∧ j ≠ v) := by
  classical
  intro fits before
  have direction (i j : I) (lt : i < j) (rev : Bool) : before rev i j ↔
      mark r i j=(if rev then (1:ℚ) else 0) := by
    have ne:=inj.ne lt.ne; dsimp [before,mark]; cases rev <;> simp [lt,lt.not_gt]; grind
  have bit i j : mark r i j=0 ∨ mark r i j=1 := by dsimp [mark]; split_ifs <;> simp
  constructor
  · intro h; obtain ⟨a,sum⟩:=(fee r).mp h
    have w i j (ne : i ≠ j) : mark r i j=a i+a j := sum i j ne
    rcases shape room a (fun i j ne => w i j ne ▸ bit i j) with ⟨b,bb,c⟩|⟨v,b,bb,c⟩
    · left; refine ⟨decide (b=1),?_⟩; intro i j lt; rw [direction _ _ lt,w _ _ lt.ne,c _ _ lt.ne]
      rcases bb with rfl|rfl <;> decide
    · let rev:=decide (b=1)
      have orientation i j (lt : i < j) : before rev i j ↔ i ≠ v ∧ j ≠ v := by
        rw [direction _ _ lt,w _ _ lt.ne,c _ _ lt.ne]; rcases bb with eq|eq <;>
          by_cases iv : i=v <;> by_cases jv : j=v <;> simp [rev,eq,iv,jv]
      refine Or.inr ⟨v,?_,rev,orientation⟩
      by_contra! inside; obtain ⟨⟨i,iv⟩,⟨j,vj⟩⟩:=inside
      have left : ¬before rev i v := fun good => ((orientation i v iv).mp good).2 rfl
      have right : ¬before rev v j := fun good => ((orientation v j vj).mp good).1 rfl
      have ij := (orientation i j (iv.trans vj)).mpr ⟨iv.ne,vj.ne.symm⟩
      have ni:=inj.ne iv.ne; have nj:=inj.ne vj.ne
      cases cr : rev <;>
        simp only [before,cr,Bool.false_eq_true,ite_false,ite_true] at left right ij <;> omega
  · intro form; apply (fee r).mpr
    rcases form with ⟨rev,h⟩|⟨v,_,rev,h⟩
    · let b : ℚ:=if rev then 1 else 0; refine ⟨fun _ => b/2,?_⟩; intro i j ne
      have read i j (lt : i < j) : mark r i j=b := (direction _ _ lt rev).mp (h i j lt)
      change mark r i j=_; rcases lt_or_gt_of_ne ne with lt|lt; · rw [read _ _ lt]; ring
      rw [sym,read _ _ lt]; ring
    · let b : ℚ:=if rev then 1 else 0; let a:=fun i => if i=v then 1-3*b/2 else b/2
      have read i j (lt : i < j) : mark r i j=a i+a j := by
        have test:=(direction i j lt rev).symm.trans (h i j lt)
        rcases bit i j with z|z <;> by_cases iv : i=v <;> by_cases jv : j=v <;> cases rev <;>
          simp only [a,b,iv,jv,ite_true,ite_false,Bool.false_eq_true,z] at test ⊢ <;>
          norm_num at test ⊢ <;> grind
      refine ⟨a,?_⟩; intro i j ne; change mark r i j=_
      rcases lt_or_gt_of_ne ne with lt|lt; · exact read i j lt
      rw [sym,read _ _ lt,add_comm]

/-- **Triple omissions surviving the pair fit must have one common potential sum.**
Use at least four names, a linearly ordered reference and an arbitrary natural
rank table. Assume all unordered inversion marks on distinct pairs are sums
of the supplied endpoint potentials. Pair and selected triple bills must use
the same free rational fees and the same offset. Such a simultaneous fit
exists exactly when the sums of potentials on all the selected triples are
equal; the common sum is not specified in advance. A family of only one
triple is never an obstruction. For a nonconstant star this says the center
belongs either to every measured triple or to none.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
positions in words. The triple recalibration criterion is local. Proved here. -/
theorem triples {I : Type*} [Fintype I] [LinearOrder I] (room : 4 ≤ Fintype.card I)
    (r : I → Nat) (a : I → ℚ) (weight : ∀ i j, i ≠ j →
      (if (i < j ∧ r j < r i) ∨ (j < i ∧ r i < r j) then (1 : ℚ) else 0) = a i + a j)
    (T : Finset (Finset I)) (three : ∀ S ∈ T, S.card = 3) :
    (∃ b : ℚ, ∃ h : I → ℚ,(∀ i j,i ≠ j → bill r {i,j}=b+h i+h j) ∧
      ∀ S ∈ T,bill r S=b+∑ i ∈ S,h i) ↔ ∃ v : ℚ, ∀ S ∈ T,(∑ i ∈ S,a i)=v := by
  classical
  let d:=fun i => ∑ j,mark r i j
  let f:=fun i => a i-d i
  have part i j (ne : i ≠ j) : bill r {i,j}=bill r ∅+f i+f j := by
    have h:=remove r {i,j}
    simp only [sum_pair ne,lt_irrefl,false_and,ite_false,zero_add,add_zero] at h
    have m : mark r i j=a i+a j := weight _ _ ne; rw [splitMark] at m
    dsimp [f,d]; linarith
  have triple S (sm : S ∈ T) : bill r S=bill r ∅+(∑ i ∈ S,f i)+∑ i ∈ S,a i := by
    obtain ⟨i,j,k,ij,ik,jk,rfl⟩:=card_eq_three.mp (three S sm)
    have off : i ∉ ({j,k}:Finset I) := by simp [ij,ik]
    have calc':=remove r {i,j,k}
    have a1 : mark r i j=a i+a j := weight i j ij
    have a2 : mark r i k=a i+a k := weight i k ik
    have a3 : mark r j k=a j+a k := weight j k jk
    rw [splitMark] at a1 a2 a3
    simp only [sum_insert off,sum_pair jk,lt_irrefl,false_and,ite_false,zero_add,
      add_zero] at calc' ⊢
    dsimp [f,d]; linarith only [calc',a1,a2,a3]
  constructor
  · rintro ⟨b,h,pair,tri⟩
    have equal i j : h i-f i=h j-f j := by
      obtain ⟨k,km⟩:=card_pos.mp (show 0 < ((univ:Finset I)\{i,j}).card by
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
        have :=card_le_two (a:=i) (b:=j); omega)
      obtain ⟨ki,kj⟩ : k ≠ i ∧ k ≠ j := by simpa using (mem_sdiff.mp km).2
      linarith [pair k i ki,part k i ki,pair k j kj,part k j kj]
    obtain ⟨x,xm⟩:=card_pos.mp (show 0 < (univ:Finset I).card by simp; omega)
    let v:=h x-f x; have e i : h i=f i+v := by dsimp [v]; linarith [equal i x]
    refine ⟨b-bill r ∅+3*v,?_⟩; intro S sm; have z:=tri S sm; simp_rw [e,sum_add_distrib] at z
    rw [sum_const,nsmul_eq_mul,three _ sm] at z; norm_num at z; linarith [triple S sm]
  · rintro ⟨v,same⟩; refine ⟨bill r ∅-2*v,fun i => f i+v,?_,?_⟩
    · intro i j ne; rw [part i j ne]; ring
    · intro S sm; rw [triple S sm,same _ sm,sum_add_distrib,sum_const,nsmul_eq_mul,three _ sm]
      push_cast; ring

end OmissionSort
