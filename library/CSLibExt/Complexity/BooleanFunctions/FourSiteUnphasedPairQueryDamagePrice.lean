/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Four-site certificates for losing the phase of two fixed-weight secrets -/

@[expose] public section
namespace UnphasedPair
open Finset

/-- **A unary report gives the number of the two secrets marking one named site.**
The observed number is zero, one or two. The two input supports may be listed in either order;
the report does not identify the secret contributing a lone mark.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named queries. The
phase-blind unary readout is local. Defined here. -/
def unary {I : Type*} [DecidableEq I] (A B : Finset I) (i : I) : ℕ :=
  (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0)

/-- **A joint report counts how many of the two secrets mark both endpoints.**
For each secret the two memberships refer to that same secret, even though the result reveals
no secret name. Coincident endpoints give the unary report; repeated pairs may have different
probe names and may be charged separately.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies coordinate queries.
The unphased joint counter is local. Defined here. -/
def joint {I : Type*} [DecidableEq I] (A B : Finset I) (i j : I) : ℕ :=
  (if i ∈ A ∧ j ∈ A then 1 else 0) + (if i ∈ B ∧ j ∈ B then 1 else 0)

private theorem witness {I : Type*} [DecidableEq I] {A B C D : Finset I}
    (norm : A.card = C.card ∧ A.card = D.card) (different : A ≠ C ∧ A ≠ D)
    (agree : ∀ i, unary A B i = unary C D i) :
    ∃ a b c d, [a, b, c, d].Nodup ∧ ∀ i j,
      ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((j = a ∨ j = b) ∧ (i = c ∨ i = d)) →
      joint A B i j ≠ joint C D i j := by
  have pick (X Y : Finset I) (eq : X.card = Y.card) (ne : X ≠ Y) : ∃ i ∈ X, i ∉ Y := by
    by_contra! all; exact ne (eq_of_subset_of_card_le all eq.ge)
  obtain ⟨a,aa,ad⟩:=pick A D norm.2 different.2
  obtain ⟨b,bd,ba⟩:=pick D A norm.2.symm different.2.symm
  obtain ⟨c,ca,cc⟩:=pick A C norm.1 different.1
  obtain ⟨d,dc,da⟩:=pick C A norm.1.symm different.1.symm
  have tag (x : I) := agree x
  have same (x : I) (yes : x ∈ A) (no : x ∉ D) : x ∉ B ∧ x ∈ C := by
    have h:=tag x; unfold unary at h; split_ifs at h <;> simp_all
  have other (x : I) (yes : x ∈ D) (no : x ∉ A) : x ∈ B ∧ x ∉ C := by
    have h:=tag x; unfold unary at h; split_ifs at h <;> simp_all
  have flip (x : I) (yes : x ∈ A) (no : x ∉ C) : x ∉ B ∧ x ∈ D := by
    have h:=tag x; unfold unary at h; split_ifs at h <;> simp_all
  have back (x : I) (yes : x ∈ C) (no : x ∉ A) : x ∈ B ∧ x ∉ D := by
    have h:=tag x; unfold unary at h; split_ifs at h <;> simp_all
  obtain ⟨ab,ac⟩:=same _ aa ad; obtain ⟨bb,bc⟩:=other _ bd ba
  obtain ⟨cb,cd⟩:=flip _ ca cc; obtain ⟨db,dd⟩:=back _ dc da
  refine ⟨a,b,c,d,by simp; grind,?_⟩; intro i j hit
  rcases hit with ⟨h,k⟩|⟨k,h⟩ <;> rcases h with rfl|rfl <;> rcases k with rfl|rfl <;>
    simp_all [joint]

/-- **Every prescribed four-site rectangle is the exact difference set of two legal secret pairs.**
On a finite roster choose four distinct sites and a common weight leaving at least two ones
and two zeros per secret. There are two genuinely different unordered pairs at that weight.
Their unary counts match everywhere, and the joint count changes exactly when the probe has
one endpoint in the first named pair and the other in the second. This assertion does not
require a probe at each possible position or a uniform erasure price.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies named queries. The
four-site realization is local. Proved here. -/
theorem attain {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ)
    (mass : 2 ≤ k ∧ k + 2 ≤ Fintype.card I)
    (a b c d : I) (distinct : [a, b, c, d].Nodup) :
    ∃ A B C D : Finset I, A.card = k ∧ B.card = k ∧ C.card = k ∧ D.card = k ∧
      A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧ (∀ i, unary A B i = unary C D i) ∧
      ∀ i j, joint A B i j ≠ joint C D i j ↔
        ((i = a ∨ i = b) ∧ (j = c ∨ j = d)) ∨ ((j = a ∨ j = b) ∧ (i = c ∨ i = d)) := by
  classical
  let F : Finset I := {a,b,c,d}; have ne:=distinct; simp only [List.nodup_cons,List.mem_cons,
    List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true,not_false_eq_true] at ne
  rcases ne with ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩
  have card : F.card = 4 := by simp [F,ab,ac,ad,bc,bd,cd]
  obtain ⟨W,free,wgt⟩:=exists_subset_card_eq (s:=univ\F) (n:=k-2) (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card]; omega)
  have away (x) (hx : x ∈ F) : x ∉ W := fun h => (mem_sdiff.mp (free h)).2 hx
  have wa:=away a (by simp [F]); have wb:=away b (by simp [F]);
  have wc:=away c (by simp [F]); have wd:=away d (by simp [F])
  let A:=insert a (insert c W); let B:=insert b (insert d W)
  let C:=insert a (insert d W); let D:=insert b (insert c W)
  have aB : a ∉ B := by simp [B,ab,ad,wa]
  have aD : a ∉ D := by simp [D,ab,ac,wa]
  have cC : c ∉ C := by simp [C,Ne.symm ac,cd,wc]
  refine ⟨A,B,C,D,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [A,ac,wa,wc,wgt]; omega
  · simp [B,bd,wb,wd,wgt]; omega
  · simp [C,ad,wa,wd,wgt]; omega
  · simp [D,bc,wb,wc,wgt]; omega
  · intro eq; exact aB (eq ▸ mem_insert_self ..)
  · intro eq; exact aD (eq ▸ mem_insert_self ..)
  · intro eq; exact cC (eq ▸ mem_insert_of_mem (mem_insert_self c W))
  · intro eq; exact aD (eq ▸ mem_insert_self ..)
  · intro i; by_cases ma : i = a <;> by_cases mb : i = b <;>
      by_cases mc : i = c <;> by_cases md : i = d <;>
      simp_all [unary,A,B,C,D]
  · intro i j
    have side (x : I) : x = a ∨ x = b ∨ x = c ∨ x = d ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) := by tauto
    rcases side i with rfl|rfl|rfl|rfl|hi <;> rcases side j with rfl|rfl|rfl|rfl|hj <;>
      simp_all [joint,A,B,C,D,Ne.symm ab,Ne.symm ac,Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

/-- **The cheapest loss of phase between two fixed-weight secrets is an attained four-site price.**
A finite roster holds two distinct binary secrets of weight $k$, with at least two marked and
two unmarked sites per secret. Every unary multiplicity is known without error. Each of
finitely many named probes counts joint positives at its two sites and has a natural erasure
price. A different unordered pair of distinct weight-$k$ secrets can fit the same retained
records for some input within the inclusive budget exactly when there are four distinct
sites, split into two pairs, whose cross-pair probes together cost at most the budget. Every
such rectangle is realized with exactly those joint disagreements. The minimum is over inputs;
a given pair of secrets need not itself attain the price.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, deterministic decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies input queries. The
anonymous two-secret margin is local. Proved here. -/
theorem price {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (u v : J → I) (fee : J → ℕ) (k budget : ℕ) (mass : 2 ≤ k ∧ k + 2 ≤ Fintype.card I) :
    (∃ A B C D : Finset I, A.card = k ∧ B.card = k ∧ C.card = k ∧ D.card = k ∧
      A ≠ B ∧ C ≠ D ∧ A ≠ C ∧ A ≠ D ∧
      (∀ i, unary A B i = unary C D i) ∧
      (∑ j, if joint A B (u j) (v j) = joint C D (u j) (v j) then 0 else fee j) ≤ budget) ↔
    ∃ a b c d : I, [a, b, c, d].Nodup ∧
      (∑ j, if (((u j = a ∨ u j = b) ∧ (v j = c ∨ v j = d)) ∨
        ((v j = a ∨ v j = b) ∧ (u j = c ∨ u j = d)))
        then fee j else 0) ≤ budget := by
  constructor
  · rintro ⟨A,B,C,D,a,b,c,d,_,_,ac,ad,un,bill⟩
    obtain ⟨i,j,m,n,nd,hit⟩:=witness ⟨a.trans c.symm,a.trans d.symm⟩ ⟨ac,ad⟩ un
    refine ⟨i,j,m,n,nd,le_trans (sum_le_sum (fun x _ => ?_)) bill⟩
    split_ifs with r q q
    · exact False.elim (hit _ _ r q)
    all_goals omega
  · rintro ⟨a,b,c,d,nd,bill⟩
    obtain ⟨A,B,C,D,na,nb,nc,nd',ab,cd,ac,ad,un,eq⟩:=attain k mass a b c d nd
    refine ⟨A,B,C,D,na,nb,nc,nd',ab,cd,ac,ad,un,?_⟩
    convert bill using 1; apply sum_congr rfl; intro x _
    split_ifs <;> first | rfl | exfalso; exact (by have h:=eq (u x) (v x); tauto)

end UnphasedPair
