/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.OSSS
import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace StatMech.OSSS.DecisionTree

open Finset
open scoped BigOperators

/-- **Decision-list trees.** A binary decision tree has list shape if each internal query
has at least one immediate leaf child. Once the answer selects such a leaf, no later rule is
consulted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.23, p. 87, defines the leaf-child shape in the decision-tree
model of Definition 3.13, p. 73, which excludes repeated path queries. The shape definition
used here also permits repeated queries. -/
def IsListShaped {E : Type*} : StatMech.OSSS.DecisionTree E → Prop
  | .leaf _ => True
  | .node _ l r => IsListShaped l ∧ IsListShaped r ∧ ((∃ b, l = .leaf b) ∨ ∃ b, r = .leaf b)

private def score {n} (c : ℤ) (w : Fin n → ℤ) (x : Fin n → Bool) :=
  c + ∑ j, if x j then w j else 0
private lemma extend {n} (c : ℤ) (w : Fin n → ℤ) (i : Fin n) (b v : Bool) :
    ∃ c' w', ∀ x, 0 < score c' w' x ↔ (if x i = b then v = true else 0 < score c w x) := by
  classical
  obtain ⟨y,_,hy⟩ :=
    (univ : Finset (Fin n → Bool)).exists_max_image (fun x => |score c w x|) univ_nonempty
  let M := |score c w y| + 1
  let bonus := if v then M else -M
  let u := if b then bonus else -bonus
  let w' := fun j => w j + (if j = i then u else 0)
  let c' := c + (if b then 0 else bonus)
  refine ⟨c',w',fun x => ?_⟩
  have expr : score c' w' x = score c w x + (if x i = b then bonus else 0) := by
    have splitSum (j : Fin n) : (if x j then w' j else 0) = (if x j then w j else 0) +
        (if j = i then (if x i then u else 0) else 0) := by
      by_cases eq : j = i <;> cases h : x j <;> simp_all [w']
    simp only [score,splitSum,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,c']
    cases b <;> cases x i <;> simp [u] <;> ring
  rw [expr]; have bound := hy x (mem_univ _)
  have lo := neg_abs_le (score c w x); have hi := le_abs_self (score c w x)
  by_cases hit : x i = b <;> cases e : v <;> simp [hit,e,bonus,M] <;> omega

/-- **Integer threshold representation for decision lists.** Every list-shaped tree over $n$
Boolean variables computes a single affine threshold: its output is true precisely when the
sum of the integer weights on the true variables, plus an integer offset, is positive.
Repeated occurrences of a variable are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.23, p. 87, asks for linear threshold representations of decision
lists; §5.1, p. 113, gives the threshold convention. The strict integer-weight representation
for the stated list trees, including repeated queries, is proved here. -/
theorem decision_list_integer_threshold {n : ℕ} (T : StatMech.OSSS.DecisionTree (Fin n))
    (shape : IsListShaped T) : ∃ (c : ℤ) (w : Fin n → ℤ), ∀ x,
      T.eval x = true ↔ 0 < c + ∑ j, if x j then w j else 0 := by
  change ∃ c w, ∀ x, T.eval x = true ↔ 0 < score c w x
  induction T with
  | leaf b => exact ⟨if b then 1 else -1,fun _ => 0,fun x => by cases b <;> simp [eval,score]⟩
  | node i t f ht hf =>
    rcases shape with ⟨st,sf,⟨v,rfl⟩|⟨v,rfl⟩⟩
    · obtain ⟨c,w,h⟩ := hf sf; obtain ⟨c',w',repr⟩ := extend c w i true v
      exact ⟨c',w',fun x => by rw [repr]; cases e : x i <;> simp [e,eval,h]⟩
    · obtain ⟨c,w,h⟩ := ht st; obtain ⟨c',w',repr⟩ := extend c w i false v
      exact ⟨c',w',fun x => by rw [repr]; cases e : x i <;> simp [e,eval,h]⟩

end StatMech.OSSS.DecisionTree
