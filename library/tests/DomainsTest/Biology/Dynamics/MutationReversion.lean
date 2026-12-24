/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.MutationReversion
import Mathlib.Tactic.NormNum

/-! # Tests for binary branching with mutation and reversion -/

open BinaryTree Domains.Biology.Dynamics.MutationReversion

-- The root does not count, even when it is a mutant.
example : typeCount 3 3 .nil = 0 := by decide

-- After one split the mutant's type can already exceed the split count.
example : typeCount 4 3 (.node () .nil .nil) = 1 := by decide

-- A second split on the left restarts mutation from zero; on the right it continues to five.
example : typeCount 1 3 (.node () (.node () .nil .nil) .nil) = 1 := by decide
example : typeCount 5 3 (.node () .nil (.node () .nil .nil)) = 1 := by decide
example : typeCount 0 3 (.node () .nil (.node () .nil .nil)) = 2 := by decide

-- At the endpoints the split count is respectively zero and infinite almost surely.
example : HasSum (splitMass 0) 1 := by
  have h : splitMass 0 = fun n : ℕ => if n = 0 then (1 : ℝ) else 0 := by
    funext n
    rw [splitMass_eq (by norm_num [Set.mem_Icc])]
    cases n <;> simp
  rw [h]
  exact hasSum_ite_eq 0 1

example : HasSum (fun n : ℕ => (n : ℝ) * splitMass 0 n) 0 := by
  have h : (fun n : ℕ => (n : ℝ) * splitMass 0 n) = fun _ => 0 := by
    funext n
    rw [splitMass_eq (by norm_num [Set.mem_Icc])]
    cases n <;> simp
  rw [h]
  exact hasSum_zero

example : ¬ HasSum (splitMass 1) 1 := by
  have h : splitMass 1 = fun _ => 0 := by
    funext n
    rw [splitMass_eq (by norm_num [Set.mem_Icc])]
    simp
  rw [h]
  exact fun hs => zero_ne_one (hasSum_zero.unique hs)

-- Zero splits and a supercritical example, without conditioning on extinction.
example : splitMass (2 / 3) 0 = 1 / 3 := by
  rw [splitMass_eq (by norm_num [Set.mem_Icc])]
  norm_num

example : splitMass (2 / 3) 2 = 8 / 243 := by
  rw [splitMass_eq (by norm_num [Set.mem_Icc])]
  norm_num [catalan_two]

example (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    shapeWeight p (.node () .nil (.node () .nil .nil)) / splitMass p 2 = 1 / 2 := by
  rw [conditional_shapeWeight hp (by simp), catalan_two]
  norm_num

-- A clock hitting the horizon exactly produces no offspring.
example (t : ℝ) (τ : List Bool → ℝ) (h : t ≤ τ []) : yuleCount t τ = 0 := by
  unfold yuleCount
  rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro w hw
  have hroot := hw [] ((List.mem_inits _ _).mpr List.nil_prefix)
  exact (not_lt_of_ge h) (by simpa [List.inits] using hroot)

-- For unit lifetimes the root has split by time two, but its children have not.
example : yuleCount 2 (fun _ => 1) = 1 := by
  have h : {w : List Bool | ∀ v ∈ w.inits, (v.inits.map fun _ => (1 : ℝ)).sum < 2} = {[]} := by
    ext w
    cases w with
    | nil => norm_num [List.inits]
    | cons b v =>
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.cons_ne_nil, iff_false]
      intro hw
      have hchild := hw [b] ((List.mem_inits _ _).mpr ⟨v, rfl⟩)
      norm_num [List.inits] at hchild
  rw [yuleCount, h, Set.encard_singleton]
