/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.FitchLabelingOptimal

/-! # Tests for the optimality of Fitch's top-down labeling -/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.FitchLabelingOptimal

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Tree Parsimony

/-- A choice function on sets of truth values that picks `true` when it can. -/
private def chooseTrue :
    {choose : Finset Bool → Bool // ∀ A : Finset Bool, A.Nonempty → choose A ∈ A} :=
  ⟨fun A => decide (true ∈ A), by
    intro A ⟨b, hb⟩
    cases b <;> by_cases ht : true ∈ A <;> simp_all⟩

/-- The tree `((a, b), c)` with unit costs on every edge, whose leaves are labeled by their
observed states. -/
private def cherryPlusOne (a b c : Bool) : Tree Bool Bool Cost :=
  node unitCost (node unitCost (leaf a) unitCost (leaf b)) unitCost (leaf c)

private theorem cherryPlusOne_isUnitCost (a b c : Bool) : IsUnitCost (cherryPlusOne a b c) :=
  ⟨rfl, rfl, ⟨rfl, rfl, trivial, trivial⟩, trivial⟩

-- For `((false, true), true)` Fitch's count is `1`, the root state is `true`, and the labeling
-- agrees with the leaves and costs `1`.
example : (fitch id (cherryPlusOne false true true)).2 = 1 := by decide
example : chooseTrue.val (fitch id (cherryPlusOne false true true)).1 = true := by decide
example : Agrees id (cherryPlusOne false true true) true
    (fitchLabeling id chooseTrue (cherryPlusOne false true true)) := by decide
example : edgeCost (cherryPlusOne false true true) true
    (fitchLabeling id chooseTrue (cherryPlusOne false true true)) = 1 := by decide

/-- A labeling of `((false, true), true)` with root state `false` that agrees with the leaves:
the inner vertex gets `false`. -/
private def rootFalse : Labeling (cherryPlusOne false true true) :=
  ((false, (false, ()), (true, ())), (true, ()))

-- This labeling costs `2`, which the theorem bounds below by Fitch's labeling.
example : Agrees id (cherryPlusOne false true true) false rootFalse := by decide
example : edgeCost (cherryPlusOne false true true) false rootFalse = 2 := by decide
example : edgeCost (cherryPlusOne false true true) true
    (fitchLabeling id chooseTrue (cherryPlusOne false true true)) ≤
      edgeCost (cherryPlusOne false true true) false rootFalse :=
  (fitchLabeling_optimal id chooseTrue _ (cherryPlusOne_isUnitCost false true true)).2.2 false
    rootFalse (by decide)

-- The single-leaf tree: the root state is the observed state and both costs are `0`.
example : chooseTrue.val (fitch id (leaf false : Tree Bool Bool Cost)).1 = false := by decide
example : edgeCost (leaf false : Tree Bool Bool Cost)
    (chooseTrue.val (fitch id (leaf false : Tree Bool Bool Cost)).1)
    (fitchLabeling id chooseTrue (leaf false : Tree Bool Bool Cost)) =
      (fitch id (leaf false : Tree Bool Bool Cost)).2 :=
  (fitchLabeling_optimal id chooseTrue (leaf false) trivial).2.1
example : edgeCost (leaf false : Tree Bool Bool Cost) false
    (fitchLabeling id chooseTrue (leaf false : Tree Bool Bool Cost)) = 0 := rfl

end CSLibExtTest.Bioinformatics.Phylogenetics.FitchLabelingOptimal
