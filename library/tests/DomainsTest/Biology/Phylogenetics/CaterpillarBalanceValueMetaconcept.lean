/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CaterpillarBalanceValueMetaconcept
import Mathlib.Tactic.NormNum

/-! # Tests for the caterpillar maximizing the balance value metaconcept -/

namespace DomainsTest.Biology.Phylogenetics.CaterpillarBalanceValueMetaconcept

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.CaterpillarBalanceValueMetaconcept
open scoped NNReal

-- The caterpillar with three leaves is the drawing `((·, ·), ·)`.
example : caterpillar 2 = .node (.node (.leaf ()) (.leaf ())) (.leaf ()) := by
  rw [caterpillar_succ, caterpillar_succ, caterpillar_zero]

-- The caterpillar with four leaves has the balance values `0`, `1` and `2`.
example : (caterpillar 3).balanceValues = {0, 1, 2} := by
  rw [balanceValues_caterpillar]
  decide

-- The fully balanced drawing with four leaves has three balance values `0`.
private def balanced4 : PlaneTree Unit :=
  .node (.node (.leaf ()) (.leaf ())) (.node (.leaf ()) (.leaf ()))

example : balanced4.balanceValues = {0, 0, 0} := by decide

example : balanced4.leaves.card = 4 := by decide

-- The balance value metaconcept given by its defining sum.
private noncomputable def bvm (f : ℝ≥0 → ℝ) (t : PlaneTree Unit) : ℝ :=
  (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum

private theorem bvm_eq (f : ℝ≥0 → ℝ) (t : PlaneTree Unit) :
    bvm f t = (t.balanceValues.map fun b : ℕ => f (b : ℝ≥0)).sum := rfl

private theorem coe_strictMono : StrictMono ((↑) : ℝ≥0 → ℝ) := fun _ _ h => NNReal.coe_lt_coe.2 h

-- With `f(b) = b`, the fully balanced tree with four leaves has value `0` and the caterpillar has
-- value `0 + 1 + 2 = 3`, as the maximization requires.
example : bvm (↑) balanced4 = 0 ∧ bvm (↑) (caterpillar 3) = 3 := by
  refine ⟨by simp [bvm, balanced4, PlaneTree.balanceValues, PlaneTree.leaves], ?_⟩
  rw [bvm, balanceValues_caterpillar]
  simp [Multiset.range_succ]
  norm_num

example : bvm (↑) balanced4 ≤ bvm (↑) (caterpillar 3) :=
  (caterpillar_maximizes_balanceValueMetaconcept bvm bvm_eq (↑) NNReal.coe_mono 3).2.1
    balanced4 (by decide)

-- The drawing with the caterpillar on the right has the caterpillar's value; for strictly
-- increasing `f` the theorem identifies it with the caterpillar up to exchanges of children.
private theorem balanceValues_mirror :
    (PlaneTree.node (.leaf ()) (caterpillar 2)).balanceValues = (caterpillar 3).balanceValues := by
  rw [balanceValues_caterpillar, PlaneTree.balanceValues, balanceValues_caterpillar,
    leaves_card_caterpillar]
  decide

example : Relation.EqvGen PlaneTree.Swap (.node (.leaf ()) (caterpillar 2)) (caterpillar 3) :=
  (caterpillar_maximizes_balanceValueMetaconcept bvm bvm_eq (↑) NNReal.coe_mono 3).2.2
    coe_strictMono _ (by simp [PlaneTree.leaves, leaves_card_caterpillar])
    (by rw [bvm_eq, bvm_eq, balanceValues_mirror])

-- Uniqueness needs a strictly increasing `f`: for a constant `f`, the fully balanced tree with four
-- leaves attains the caterpillar's value, but its Colless index `0` differs from the caterpillar's
-- `3`, so it is not the caterpillar up to exchanges of children.
private theorem collessIndex_eq_of_eqvGen {s t : PlaneTree Unit}
    (h : Relation.EqvGen PlaneTree.Swap s t) : s.collessIndex = t.collessIndex := by
  induction h with
  | rel s t h => exact h.collessIndex_eq
  | refl => rfl
  | symm s t _ ih => exact ih.symm
  | trans s t u _ _ ih ih' => exact ih.trans ih'

example : bvm (fun _ => 1) balanced4 = bvm (fun _ => 1) (caterpillar 3) := by
  rw [bvm, bvm, balanceValues_caterpillar]
  simp [balanced4, PlaneTree.balanceValues, PlaneTree.leaves]

example : ¬ Relation.EqvGen PlaneTree.Swap balanced4 (caterpillar 3) := by
  intro h
  have h' := collessIndex_eq_of_eqvGen h
  rw [PlaneTree.collessIndex, PlaneTree.collessIndex, balanceValues_caterpillar] at h'
  revert h'
  decide

end DomainsTest.Biology.Phylogenetics.CaterpillarBalanceValueMetaconcept
