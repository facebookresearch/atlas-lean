/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PolynomialQueryRank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace PolynomialQueryRankTest
open Complexity.PolynomialQueryRank MvPolynomial Matrix

-- The adaptive nonzero branch can query an extra point that is absent from the zero
-- transcript. It cannot rescue this tester from a polynomial that vanishes at zero.
private def branch : Test (Fin 1 → ℚ) ℚ := .ask (fun _ ↦ 0) (fun y ↦
  if y = 0 then .leaf true else .ask (fun _ ↦ 1) (fun _ ↦ .leaf false))
example : zeroPath branch = [fun _ ↦ 0] ∧ verdict (fun x ↦ eval x (X 0)) branch = true ∧
    eval (fun _ : Fin 1 ↦ (1 : ℚ)) (X 0) ≠ 0 := by
  simp [branch, zeroPath, verdict, MathlibExt.Probability.AdaptiveIndependentTables.run, eval_X]

-- Dimension three for the univariate space degree ≤2 would give three evaluations over
-- an infinite field. Over F₂ a nonzero formal polynomial can vanish as a function: this
-- is why the identity guarantee distinguishes those meanings.
example : let p : MvPolynomial (Fin 1) (ZMod 2) := X 0 ^ 2 - X 0
    p ≠ 0 ∧ ∀ x : Fin 1 → ZMod 2, eval x p = 0 := by
  intro p; constructor
  · intro h
    have he : (X 0 : MvPolynomial (Fin 1) (ZMod 2))^2 = X 0 := sub_eq_zero.mp h
    have eq := congrArg MvPolynomial.totalDegree he
    simp only [totalDegree_X_pow,totalDegree_X] at eq
    omega
  · intro x; simp [p,eval_X]

-- The lower and matching upper bound need no large-field condition on the multilinear family.
example (t : Test (Fin 3 → ZMod 2) (ZMod 2))
    (h : ∀ p : MvPolynomial (Fin 3) (ZMod 2), p.totalDegree ≤ 3 →
      (verdict (fun x ↦ eval x p) t = true ↔ ∀ x, eval x p = 0)) :
    8 ≤ (zeroPath t).toFinset.card := oracle_lower 3 t h

end PolynomialQueryRankTest
