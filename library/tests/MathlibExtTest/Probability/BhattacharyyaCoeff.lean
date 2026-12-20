/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BhattacharyyaCoeff
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Tactic.NormNum

@[expose] public section

open MathlibExt.Quantum.ClassicalFuchsVanDeGraaf

namespace MathlibExtTest.Probability.BhattacharyyaCoeff

private def pointMass : Fin 2 → ℝ :=
  fun x => if x = 0 then 1 else 0

private def weightedVector : Fin 2 → ℝ :=
  fun x => if x = 0 then 1 else 2

/-- Symmetry applies to two distinct, explicit finite vectors. -/
example :
    bhattacharyyaCoeff pointMass weightedVector =
      bhattacharyyaCoeff weightedVector pointMass :=
  bhattacharyyaCoeff_comm pointMass weightedVector

/-- Both sides of the symmetry test evaluate to `1`. -/
example :
    bhattacharyyaCoeff pointMass weightedVector = 1 ∧
      bhattacharyyaCoeff weightedVector pointMass = 1 := by
  norm_num [bhattacharyyaCoeff, pointMass, weightedVector, Fin.sum_univ_two]

private noncomputable def probabilityVector : Fin 2 → ℝ :=
  fun x => if x = 0 then 1 / 4 else 3 / 4

/-- A nonnegative probability vector has self-coefficient one. -/
example :
    bhattacharyyaCoeff probabilityVector probabilityVector = 1 :=
  bhattacharyyaCoeff_self_eq_one probabilityVector
    (by
      intro x
      by_cases h : x = 0
      · norm_num [probabilityVector, h]
      · norm_num [probabilityVector, h])
    (by
      norm_num [probabilityVector, Fin.sum_univ_two])

/-- On `Unit`, the vector constantly equal to `-1` has self-coefficient `1`,
but total mass `-1`, so the self-coefficient formula fails without nonnegativity. -/
example :
    (let p : Unit → ℝ := fun _ => -1
     bhattacharyyaCoeff p p = 1 ∧
       (∑ x : Unit, p x) = -1 ∧
       bhattacharyyaCoeff p p ≠ ∑ x : Unit, p x) := by
  norm_num [bhattacharyyaCoeff]

end MathlibExtTest.Probability.BhattacharyyaCoeff
