/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Logics.Propositional.ThresholdFrege

/-! # Threshold truth tables, rule premises, and proof measures -/

namespace CSLibExtTest.ThresholdFrege

open Cslib.Logic.ThresholdFrege

private def a : Formula := .atom 0
private def b : Formula := .atom 1
private def c : Formula := .atom 2

-- The threshold denotes "at least", counts repeated inputs, and can fail by one.
example : (Formula.th 2 [.verum, .verum, .falsum]).eval (fun _ ↦ false) = true := by decide
example : (Formula.th 3 [.verum, .verum, .falsum]).eval (fun _ ↦ false) = false := by decide

-- The endpoint and singleton abbreviations are syntactic, not only semantic.
example : Formula.th 0 [a, b] = .verum := rfl
example : Formula.th 3 [a, b] = .falsum := rfl
example : Formula.th 1 [a] = a := rfl

-- Wide fan-in adds one level and one connective, not one per argument.
example : (Formula.th 2 [a, b, .neg c]).depth = 2 ∧
    (Formula.th 2 [a, b, .neg c]).size = 2 := by decide

-- The one-left scheme uses a separate premise for each disjunct.
example : Rule [([a], []), ([b], [])] ([Formula.th 1 [a, b]], []) :=
  Rule.oneLeft [a, b] [] [] (by decide)

-- The second premise uses the decremented threshold on the tail.
example : Rule [([], [Formula.th 2 [b, c], a]), ([], [Formula.th 1 [b, c]])]
    ([], [Formula.th 2 [a, b, c]]) :=
  Rule.thresholdRight 1 a [b, c] [] [] (by simp)

private def twoTrue : Proof (Formula.th 2 [.verum, .verum]) where
  earlier := [([], [.verum])]
  valid := IsDerivation.snoc
    (IsDerivation.snoc (premises := []) .nil (by simp) .trueRight)
    (by simp)
    (Rule.allRight [.verum, .verum] [] [] (by decide))

-- Both premises can refer to the same earlier axiom. The axiom and two true inputs have size zero.
example : twoTrue.size = 1 ∧ twoTrue.depth = 1 := by decide

end CSLibExtTest.ThresholdFrege
