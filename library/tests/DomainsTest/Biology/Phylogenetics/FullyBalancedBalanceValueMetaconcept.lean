/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FullyBalancedBalanceValueMetaconcept

/-! # Tests for the fully balanced tree minimizing the balance value metaconcept -/

namespace DomainsTest.Biology.Phylogenetics.FullyBalancedBalanceValueMetaconcept

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.FullyBalancedBalanceValueMetaconcept
open scoped NNReal

-- The fully balanced drawing with four leaves, and a caterpillar drawing with four leaves.
private def balanced4 : PlaneTree Unit :=
  .node (.node (.leaf ()) (.leaf ())) (.node (.leaf ()) (.leaf ()))

private def cat4 : PlaneTree Unit :=
  .node (.node (.node (.leaf ()) (.leaf ())) (.leaf ())) (.leaf ())

private theorem balanced4_allLeavesAtDepth : balanced4.AllLeavesAtDepth 2 :=
  .node (.node (.leaf ()) (.leaf ())) (.node (.leaf ()) (.leaf ()))

example : cat4.leaves.card = 2 ^ 2 := by decide

-- The balance value metaconcept given by its defining sum.
private noncomputable def bvm (f : ℝ≥0 → ℝ) (t : PlaneTree Unit) : ℝ :=
  (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum

private theorem bvm_eq (f : ℝ≥0 → ℝ) (t : PlaneTree Unit) :
    bvm f t = (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum := rfl

private theorem coe_strictMono : StrictMono ((↑) : ℝ≥0 → ℝ) := fun _ _ h => NNReal.coe_lt_coe.2 h

-- The one-vertex tree is the only drawing whose leaves all have depth `0`.
example : ∀ s : PlaneTree Unit, s.AllLeavesAtDepth 0 → s = .leaf () := fun _ hs =>
  (fullyBalanced_minimizes_balanceValueMetaconcept bvm bvm_eq (↑) NNReal.coe_mono 0).1.unique
    hs (.leaf ())

-- With `f(b) = b`, the fully balanced tree with four leaves has value `0` and the caterpillar
-- drawing has value `0 + 1 + 2 = 3`, as the minimization requires.
example : bvm (↑) balanced4 = 0 ∧ bvm (↑) cat4 = 3 := by
  constructor
  · simp [bvm, balanced4, PlaneTree.balanceValues, PlaneTree.leaves]
  · have h31 : Nat.dist 3 1 = 2 := rfl
    have h21 : Nat.dist 2 1 = 1 := rfl
    simp [bvm, cat4, PlaneTree.balanceValues, PlaneTree.leaves, h31, h21]
    norm_num

example : bvm (↑) balanced4 ≤ bvm (↑) cat4 :=
  (fullyBalanced_minimizes_balanceValueMetaconcept bvm bvm_eq (↑) NNReal.coe_mono 2).2.1
    balanced4 cat4 balanced4_allLeavesAtDepth (by decide)

-- For strictly increasing `f`, a drawing with four leaves attaining the minimum is the fully
-- balanced drawing.
example (t : PlaneTree Unit) (ht : t.leaves.card = 2 ^ 2) (h : bvm (↑) t = bvm (↑) balanced4) :
    t = balanced4 :=
  (fullyBalanced_minimizes_balanceValueMetaconcept bvm bvm_eq (↑) NNReal.coe_mono 2).2.2
    coe_strictMono balanced4 t balanced4_allLeavesAtDepth ht h

-- Uniqueness needs a strictly increasing `f`: for a constant `f`, the caterpillar drawing attains
-- the fully balanced tree's value without being that tree.
example : bvm (fun _ => 1) cat4 = bvm (fun _ => 1) balanced4 ∧ cat4 ≠ balanced4 := by
  refine ⟨?_, by decide⟩
  simp [bvm, cat4, balanced4, PlaneTree.balanceValues, PlaneTree.leaves]

end DomainsTest.Biology.Phylogenetics.FullyBalancedBalanceValueMetaconcept
