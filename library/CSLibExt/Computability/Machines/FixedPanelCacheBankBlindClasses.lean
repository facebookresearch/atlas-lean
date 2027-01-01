/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Fixed-size eviction tests in a cache with unreported banks -/

@[expose] public section
namespace CachePanel
open Finset

/-- **A target is evicted when sufficiently many distinct interfering names share its bank.**
The target is loaded first, the panel visits distinct other names exactly
once, and the target is revisited. The finite set C contains its other bank
members. A panel S returns a miss if its intersection with C has at least A
members. For a least-recently-used bank this is the usual eviction condition;
the register itself allows arbitrary finite sets and natural thresholds.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed visits. The eviction panel is local. Defined here. -/
def miss {I : Type*} [DecidableEq I] (C : Finset I) (A : ℕ) (S : Finset I) : Prop :=
  A≤(S∩C).card

private theorem fill {I : Type*} [DecidableEq I] (U C : Finset I) (cc : C ⊆ U) (k j : ℕ) :
    (∃ S ⊆ U, S.card=k ∧ (S∩C).card=j) ↔ j≤C.card ∧ j≤k ∧ k-j≤(U\C).card := by
  constructor
  · rintro ⟨S,su,sz,occ⟩; have w:=card_sdiff_add_card_inter S C
    have sub : S\C⊆U\C := sdiff_subset_sdiff su Subset.rfl
    exact ⟨occ ▸ card_le_card inter_subset_right,sz ▸ occ ▸ card_le_card inter_subset_left,by
      have h:=card_le_card sub; omega⟩
  · rintro ⟨inC,jk,outC⟩; obtain ⟨X,xc,xn⟩:=exists_subset_card_eq inC
    obtain ⟨Y,yc,yn⟩:=exists_subset_card_eq outC
    have dis : Disjoint X Y := disjoint_left.mpr (fun i xm ym => (mem_sdiff.mp (yc ym)).2 (xc xm))
    have e : (X∪Y)∩C=X := by
      ext i; constructor
      · intro h; obtain ⟨u,m⟩:=mem_inter.mp h; rcases mem_union.mp u with x|y
        · exact x
        · exact False.elim ((mem_sdiff.mp (yc y)).2 m)
      · intro h; exact mem_inter.mpr ⟨mem_union_left _ h,xc h⟩
    refine ⟨X∪Y,union_subset (xc.trans cc) (yc.trans sdiff_subset),?_,by rw [e,xn]⟩
    rw [card_union_of_disjoint dis,xn,yn]; omega

/-- **A fixed-size row changes precisely when its threshold lies inside the attainable range.**
Give a finite roster U of possible interfering names, its subcollection C
in the target bank, a positive bank capacity A, and a panel size k no larger
than U. All panels have size k. Every panel hits exactly when k or the size
of C is smaller than A. Every panel misses exactly when the panel must use
at least A in-bank names even after including all outsiders. Otherwise both
answers occur, including at the two adjacent occupancy levels A and A minus
one. Zero-size panels and an empty bank subcollection are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies addressed tape blocks. The constant-row boundaries are local. Proved here. -/
theorem range {I : Type*} [DecidableEq I] (U C : Finset I) (cc : C ⊆ U) (k A : ℕ)
    (room : k ≤ U.card) (positive : 0 < A) :
    ((∀ S ⊆ U,S.card=k → ¬miss C A S) ↔ min k C.card<A) ∧
    ((∀ S ⊆ U,S.card=k → miss C A S) ↔ A≤k-(U\C).card) ∧
    ((∃ S ⊆ U,S.card=k ∧ (S∩C).card=A) ∧ (∃ S ⊆ U,S.card=k ∧ (S∩C).card=A-1) ↔
      A≤min k C.card ∧ k-(U\C).card<A) := by
  have cap := card_sdiff_of_subset cc; have sz:=card_le_card cc
  have upper:=(fill U C cc k (min k C.card)).mpr (by omega)
  have lower:=(fill U C cc k (k-(U\C).card)).mpr (by omega)
  obtain ⟨X,xs,xk,xn⟩:=upper; obtain ⟨Y,ys,yk,yn⟩:=lower
  constructor
  · constructor
    · intro all; have no:=all X xs xk; dsimp [miss] at no; omega
    · intro hi S su sk; have h:=(fill U C cc k (S∩C).card).mp ⟨S,su,sk,rfl⟩; dsimp [miss]; omega
  constructor
  · constructor
    · intro all; have yes:=all Y ys yk; dsimp [miss] at yes; omega
    · intro lo S su sk; have h:=(fill U C cc k (S∩C).card).mp ⟨S,su,sk,rfl⟩; dsimp [miss]; omega
  · rw [fill U C cc,fill U C cc]; omega

/-- **A one-name exchange can change a hit into a miss exactly across a visible bank boundary.**
On one finite roster of interfering names, the in-bank set is C. Use a
positive capacity A and a fixed panel size k. Assume A is at most both k
and the size of C, but larger than k minus the number of outsiders. Choose
an input name i and a roster name j. A common panel background of size k minus
one avoiding them gives a miss after adding i and a hit after adding j
exactly when i belongs to C and j does not. Thus the informative row
identifies named membership, not merely the number of bank partners.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named tape addresses. The direction of an informative exchange is local. Proved here. -/
theorem swap {I : Type*} [DecidableEq I] (U C : Finset I) (cc : C ⊆ U) (k A : ℕ)
    (pos : 0 < A) (upper : A ≤ min k C.card) (lower : k - (U \ C).card < A)
    (i j : I) (jm : j ∈ U) :
    (∃ S ⊆ U, i ∉ S ∧ j ∉ S ∧ S.card+1=k ∧ miss C A (insert i S) ∧ ¬miss C A (insert j S)) ↔
      i ∈ C ∧ j ∉ C := by
  classical
  have delta (S : Finset I) (x : I) (xm : x ∉ S) :
      ((insert x S)∩C).card=(S∩C).card+if x ∈ C then 1 else 0 := by
    by_cases m : x ∈ C
    · rw [insert_inter_of_mem m,card_insert_of_notMem (fun h => xm (mem_inter.mp h).1)]; simp [m]
    · rw [insert_inter_of_notMem m]; simp [m]
  constructor
  · rintro ⟨S,_,ni,nj,_,hi,hj⟩; dsimp [miss] at hi hj
    rw [delta _ _ ni] at hi; rw [delta _ _ nj] at hj
    by_cases a : i ∈ C <;> by_cases b : j ∈ C <;> simp_all; omega
  · rintro ⟨ic,jc⟩; have ip:=card_pos.mpr ⟨i,ic⟩; have jo : j ∈ U\C := mem_sdiff.mpr ⟨jm,jc⟩
    have cp := card_erase_of_mem ic; have op:=card_erase_of_mem jo
    obtain ⟨X,xc,xn⟩:=exists_subset_card_eq (show A-1≤(C.erase i).card by omega)
    obtain ⟨Y,yc,yn⟩:=exists_subset_card_eq (show k-A≤((U\C).erase j).card by omega)
    have Xsub : X⊆C := xc.trans (erase_subset ..); have Ysub : Y⊆U\C := yc.trans (erase_subset ..)
    have dis : Disjoint X Y := disjoint_left.mpr (fun z x y => (mem_sdiff.mp (Ysub y)).2 (Xsub x))
    have win : (X∪Y)∩C=X := by ext z; simp only [mem_inter,mem_union]; grind
    have ni : i ∉ X∪Y := by intro h; rcases mem_union.mp h with x|y
                            · exact (mem_erase.mp (xc x)).1 rfl
                            · exact (mem_sdiff.mp (Ysub y)).2 ic
    have nj : j ∉ X∪Y := by intro h; rcases mem_union.mp h with x|y
                            · exact jc (Xsub x)
                            · exact (mem_erase.mp (yc y)).1 rfl
    refine ⟨X∪Y,union_subset (Xsub.trans cc) (Ysub.trans sdiff_subset),ni,nj,?_,?_,?_⟩
    · rw [card_union_of_disjoint dis,xn,yn]; omega
    · dsimp [miss]; rw [delta _ _ ni,win,xn,ite_eq_left ic]; omega
    · dsimp [miss]; rw [delta _ _ nj,win,xn,ite_eq_right jc]; omega

private theorem recover {I : Type*} [DecidableEq I] (U C D : Finset I) (cu : C ⊆ U) (du : D ⊆ U)
    (k A B : ℕ) (ap : 0 < A) (bp : 0 < B) (au : A ≤ min k C.card) (al : k - (U \ C).card < A)
    (bu : B ≤ min k D.card) (bl : k - (U \ D).card < B)
    (obs : ∀ S ⊆ U, S.card = k → (miss C A S ↔ miss D B S)) : C ⊆ D := by
  have co : (U \ C).Nonempty := card_pos.mp (by omega)
  obtain ⟨j,jm⟩:=co; obtain ⟨ju,jc⟩:=mem_sdiff.mp jm
  intro i ic
  obtain ⟨S,su,ni,nj,sk,ix,jx⟩:=(swap U C cu k A ap au al i j ju).mpr ⟨ic,jc⟩
  have hi:=obs (insert i S) (insert_subset (cu ic) su) (by rwa [card_insert_of_notMem ni])
  have hj:=obs (insert j S) (insert_subset ju su) (by rwa [card_insert_of_notMem nj])
  exact ((swap U D du k B bp bu bl i j ju).mp ⟨S,su,ni,nj,sk,hi.mp ix,fun h => jx (hj.mpr h)⟩).1

/-- **Two fixed-size eviction rows agree only at the same visible bank or within one blind class.**
On a finite roster U take all panels of one fixed size k no larger than the
roster. Two candidate in-bank sets are subsets of U and both capacities are
positive integers. The rows agree exactly when both always hit, both always
miss, or both bank sets and both capacities coincide. The constant-hit
condition is that k or the partner count is below capacity; the constant-miss
condition is that k minus the outsider count is at least capacity. In a bank
partition this applies separately at every target after removing the target.
One nonconstant row fixes the common capacity and all its named partners.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies named addresses. The fixed-panel ambiguity classes are local. Proved here. -/
theorem fibers {I : Type*} [DecidableEq I] (U C D : Finset I) (cu : C ⊆ U) (du : D ⊆ U)
    (k A B : ℕ) (room : k ≤ U.card) (ap : 0 < A) (bp : 0 < B) :
    (∀ S ⊆ U, S.card=k → (miss C A S ↔ miss D B S)) ↔
      (min k C.card<A ∧ min k D.card<B) ∨ (A≤k-(U\C).card ∧ B≤k-(U\D).card) ∨ C=D ∧ A=B := by
  have r:=range U C cu k A room ap; have s:=range U D du k B room bp
  constructor
  · intro obs
    have hits : min k C.card<A ↔ min k D.card<B := by
      rw [←r.1,←s.1]; constructor <;> intro h S su sk
      · exact fun m => h S su sk ((obs S su sk).mpr m)
      · exact fun m => h S su sk ((obs S su sk).mp m)
    have misses : A≤k-(U\C).card ↔ B≤k-(U\D).card := by
      rw [←r.2.1,←s.2.1]; constructor <;> intro h S su sk
      · exact (obs S su sk).mp (h S su sk)
      · exact (obs S su sk).mpr (h S su sk)
    by_cases lower : min k C.card<A; · exact Or.inl ⟨lower,hits.mp lower⟩
    by_cases upper : A≤k-(U\C).card; · exact Or.inr (Or.inl ⟨upper,misses.mp upper⟩)
    have ac:=le_of_not_gt lower; have bc:=le_of_not_gt (mt hits.mpr lower)
    have ax:=lt_of_not_ge upper; have bx:=lt_of_not_ge (mt misses.mpr upper)
    have cd:=recover U C D cu du k A B ap bp ac ax bc bx obs
    have dc:=recover U D C du cu k B A bp ap bc bx ac ax (fun S su sk => (obs S su sk).symm)
    have e:=Subset.antisymm cd dc; subst D
    obtain ⟨S,su,sk,sn⟩:=((range U C cu k A room ap).2.2.mpr ⟨ac,ax⟩).1
    obtain ⟨T,tu,tk,tn⟩:=((range U C du k B room bp).2.2.mpr ⟨bc,bx⟩).1
    have f:=obs S su sk; have g:=obs T tu tk; dsimp [miss] at f g; rw [sn] at f; rw [tn] at g
    exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  · rintro (⟨a,b⟩|⟨a,b⟩|⟨rfl,rfl⟩) S su sk
    · exact iff_of_false (r.1.mpr a S su sk) (s.1.mpr b S su sk)
    · exact iff_of_true (r.2.1.mpr a S su sk) (s.2.1.mpr b S su sk)
    · rfl

end CachePanel
