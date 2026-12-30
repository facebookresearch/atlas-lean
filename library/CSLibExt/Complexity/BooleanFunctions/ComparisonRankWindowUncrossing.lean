/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! # Uncrossing rank windows after comparison queries -/

@[expose] public section
namespace RankWindow
open Finset

/-- **Independent rank-window feasibility already suffices for comparison-compatible placement.**
Number the items in one extension of the known comparisons, from zero through $n-1$.
Each window has a first and a last admissible slot. Both endpoints are nondecreasing
along each known strict comparison, but not necessarily between incomparable items.
The union of the windows of any set of items must cover at least that many slots.
This condition suffices even though a particular matching can violate comparisons.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives input queries. Read for
the matching result: the finite-family Hall theorem in Mathlib. Philip Hall, "On
representatives of subsets" (1935) (not read; unverified). The uncrossing result is local.
Proved here. -/
theorem feasible {n : Nat} (E : Fin n → Fin n → Prop) (l u : Fin n → Nat)
    (numbered : ∀ i j, E i j → i < j) (ordered : ∀ i j, E i j → l i ≤ l j ∧ u i ≤ u j) :
    let W := fun i => univ.filter (fun j : Fin n => l i ≤ j.val ∧ j.val ≤ u i)
    (∀ S : Finset (Fin n),S.card≤(S.biUnion W).card) ↔
      ∃ p : Equiv.Perm (Fin n),(∀ i,p i ∈ W i) ∧ ∀ i j,E i j → p i < p j := by
  classical
  intro W; rw [all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f,inj,fit⟩
    let P := (univ : Finset (Equiv.Perm (Fin n))).filter (fun p => ∀ i,p i ∈ W i)
    let pot := fun p : Equiv.Perm (Fin n) => ∑ i : Fin n,(i.val : ℤ)*(p i).val
    have fm : Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩ ∈ P :=
      mem_filter.mpr ⟨mem_univ _,fit⟩
    obtain ⟨p,pm,maximal⟩ := exists_max_image P pot ⟨_,fm⟩
    have ok := (mem_filter.mp pm).2; refine ⟨p,ok,?_⟩; intro a b edge
    have ab := numbered a b edge; have endpoints := ordered a b edge; by_contra! rev
    have strict : p b < p a := lt_of_le_of_ne rev (fun e => ab.ne (p.injective e).symm)
    let q := (Equiv.swap a b).trans p
    have qa : q a=p b := by simp [q]
    have qb : q b=p a := by simp [q]
    have same i (na : i≠a) (nb : i≠b) : q i=p i := by simp [q,Equiv.swap_apply_def,na,nb]
    have qm : q ∈ P := by
      apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; intro i
      have aa := (mem_filter.mp (ok a)).2; have bb := (mem_filter.mp (ok b)).2
      by_cases ia : i=a
      · subst i; rw [qa]; apply mem_filter.mpr; exact ⟨mem_univ _,by omega⟩
      · by_cases ib : i=b
        · subst i; rw [qb]; apply mem_filter.mpr; exact ⟨mem_univ _,by omega⟩
        · rw [same i ia ib]; exact ok i
    have lim := maximal q qm
    let change := fun i : Fin n => (i.val : ℤ)*(q i).val-(i.val : ℤ)*(p i).val
    have sum : pot q-pot p=∑ i,change i := by simp [pot,change,sum_sub_distrib]
    have vals : (∑ i,change i)=change a+change b := by
      have each i : change i=(if i=a then change a else 0)+(if i=b then change b else 0) := by
        by_cases ia : i=a <;> by_cases ib : i=b <;> simp_all [change]
      calc
        _ = _ := sum_congr rfl (fun i _ => each i)
        _ = _ := by rw [sum_add_distrib]; simp
    rw [vals] at sum; dsimp only [change] at sum; rw [qa,qb] at sum
    have h : 0<((b.val:ℤ)-a.val)*((p a).val-(p b).val : ℤ) :=
      mul_pos (by omega) (by omega)
    nlinarith
  · rintro ⟨p,h,_⟩; exact ⟨p,p.injective,h⟩

end RankWindow
