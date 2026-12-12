/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-! # Deleting one key from a random safe-prefix experiment -/

@[expose] public section
namespace PrefixLoss
open Finset

/-- **A successful nonempty prefix contributes one unit to the total accepted prefix length.**
For a hereditary family, accepted prefixes precede every rejected prefix. Processing
the order from its end counts the same initial run of successes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random paths.
This stopped exposure count is local. Defined here. -/
def safeLength {I : Type*} [DecidableEq I] (P : Finset I → Bool) (rev : List I) : Nat :=
  match rev with
  | [] => 0 | a::w => (if P (insert a w.toFinset) then 1 else 0)+safeLength P w

/-- **Every permutation of the restricted set is sampled once, in reverse exposure order.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random choices. The
finite sample space is local. Defined here. -/
private noncomputable def orders {I : Type*} [DecidableEq I] (U : Finset I) :=
  U.toList.permutations.toFinset

/-- **The mean safe prefix on a set minus its deletion mean recovers its acceptance bit.**
The empty set is always feasible. The measurement on a nonempty set is the average
of its one-key-deletion means plus one or zero according as the whole set is feasible
or not. A rational table is therefore attainable precisely when its empty entry is
zero and the recovered nonempty entries are binary with hereditary one-set. This
characterizes all realizable tables and identifies their unique acceptance family.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite probabilistic computation paths, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives uniform finite
choices. The deletion inverse and recognition are local. Proved here. -/
theorem inverse {I : Type*} [DecidableEq I] (H : Finset I → ℚ) :
    let mean := fun P (U : Finset I) =>
      (∑ w ∈ U.toList.permutations.toFinset,(safeLength P w : ℚ))/U.card.factorial
    let gap := fun U : Finset I => H U-(∑ i ∈ U,H (U.erase i))/U.card
    let safe := fun U : Finset I => decide (U=∅ ∨ gap U=1)
    let down := fun (P : Finset I → Bool) => P ∅=true ∧ ∀ A B,A ⊆ B → P B=true → P A=true
    (∃ P,down P ∧ H=mean P) ↔ H ∅=0 ∧
      (∀ U,U.Nonempty → gap U=0 ∨ gap U=1) ∧ down safe := by
  classical
  intro mean gap safe down
  have mem (U : Finset I) (w : List I) : w ∈ orders U ↔ w.Nodup ∧ w.toFinset=U := by
    simp only [orders,List.mem_toFinset,List.mem_permutations]; constructor
    · intro p; exact ⟨p.nodup_iff.mpr U.nodup_toList,by ext i; simpa using (p.mem_iff (a:=i))⟩
    · rintro ⟨nd,e⟩; apply List.perm_ext_iff_of_nodup nd U.nodup_toList |>.2; intro i
      simp only [mem_toList,←e,List.mem_toFinset]
  have size (U : Finset I) : (orders U).card=U.card.factorial := by
    rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ U.nodup_toList),
      List.length_permutations,length_toList]
  have law (P) (U : Finset I) (non : U.Nonempty) :
      mean P U=(if P U then 1 else 0)+(∑ i ∈ U,mean P (U.erase i))/U.card := by
    let parts := fun i => (orders (U.erase i)).image (i::·)
    have eq : orders U=U.biUnion parts := by
      ext v; rw [mem,mem_biUnion]; constructor
      · rintro ⟨nd,sv⟩; cases v with
        | nil => have h : U=∅ := sv.symm; exact (non.ne_empty h).elim
        | cons i w =>
          have im : i ∈ U := sv ▸ by simp
          have tail' : w.toFinset=U.erase i := by
            rw [←sv,List.toFinset_cons,erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
          exact ⟨i,im,mem_image.mpr ⟨w,(mem ..).2 ⟨(List.nodup_cons.mp nd).2,tail'⟩,rfl⟩⟩
      · rintro ⟨i,im,pm⟩; obtain ⟨w,wm,rfl⟩ := mem_image.mp pm
        obtain ⟨nd,sv⟩ := (mem ..).1 wm
        have no : i ∉ w := fun h => notMem_erase _ _ (sv ▸ List.mem_toFinset.mpr h)
        exact ⟨List.nodup_cons.mpr ⟨no,nd⟩,by simp [sv,insert_erase im]⟩
    have dis : (↑U : Set I).PairwiseDisjoint parts := by
      intro a _ b _ diff; apply disjoint_left.mpr; intro v l r
      obtain ⟨u,_,rfl⟩ := mem_image.mp l; obtain ⟨w,_,e⟩ := mem_image.mp r
      exact diff (List.cons.inj e).1.symm
    let bit : ℚ := if P U then 1 else 0
    let f : ℚ := (U.card-1).factorial
    have fn : f ≠ 0 := by dsimp [f]; positivity
    have un : (U.card : ℚ) ≠ 0 := by exact_mod_cast (card_pos.mpr non).ne'
    have fact : (U.card.factorial : ℚ)=U.card*f := by
      have pos := card_pos.mpr non
      have h := Nat.factorial_succ (U.card-1); rw [show U.card-1+1=U.card by omega] at h
      dsimp only [f]; exact_mod_cast h
    have block i (im : i ∈ U) :
        (∑ w ∈ parts i,(safeLength P w : ℚ))=f*(bit+mean P (U.erase i)) := by
      dsimp only [parts]; rw [sum_image (List.cons_injective (a:=i)).injOn]
      have row (w) (wm : w ∈ orders (U.erase i)) :
          (safeLength P (i::w) : ℚ)=bit+safeLength P w := by
        have e := ((mem ..).1 wm).2
        cases h : P U <;> simp [safeLength,e,insert_erase im,h,bit]
      rw [sum_congr rfl row,sum_add_distrib,sum_const,nsmul_eq_mul,size,card_erase_of_mem im]
      dsimp only [mean]; rw [card_erase_of_mem im]
      change f*bit+_=f*(bit+_/f); field_simp; rfl
    dsimp only [mean]
    rw [show U.toList.permutations.toFinset = U.biUnion parts from eq, sum_biUnion dis,
      sum_congr rfl block,fact,←mul_sum,sum_add_distrib,
      sum_const,nsmul_eq_mul]; change _=bit+_; field_simp; ring
  have initial (P) : mean P ∅=0 := by simp [mean,safeLength]
  constructor
  · rintro ⟨P,shape,eq⟩
    have bits U (m : U.Nonempty) : gap U=if P U then 1 else 0 := by
      dsimp [gap]; rw [eq,law P U m]; ring
    have same : safe=P := by
      funext U; by_cases empty : U=∅
      · subst U; simp [safe,shape.1]
      · cases h : P U <;> simp [safe,empty,bits U (nonempty_iff_ne_empty.mpr empty),h]
    refine ⟨eq ▸ initial P,fun U m => ?_,same ▸ shape⟩
    rw [bits U m]; split <;> simp
  · rintro ⟨z,bits,shape⟩; refine ⟨safe,shape,?_⟩; funext U
    induction U using Finset.strongInductionOn with | _ U ih =>
      by_cases empty : U=∅
      · subst U; exact z.trans (initial safe).symm
      · have m := nonempty_iff_ne_empty.mpr empty
        have eq : (∑ i ∈ U,H (U.erase i))=∑ i ∈ U,mean safe (U.erase i) :=
          sum_congr rfl (fun i im => ih _ (erase_ssubset im))
        rw [law safe U m,←eq]; obtain b|b := bits U m <;> simp [safe,empty,b] <;>
          dsimp only [gap] at b <;> linarith

end PrefixLoss
