/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Enumerative.KingFlatPOPAboveFourSymmetry
import MathlibExt.Combinatorics.Enumerative.KingFlatPOPCoefficientEvaluation

/-! # Tests for the reverse-complement identity -/

namespace MetaMathlibExt

private def weights : Fin 4 → ℤ := ![2, 3, 5, 7]

private def swapRecords : Equiv.Perm (Fin 4) := Equiv.swap 2 3

-- A length-five enumeration distinguishes all three assignments used below. There are six
-- avoiders on each side. In (asc, des, left record, right record) order, the Q₄ histogram is
-- (1,3,3,1) once, (1,3,3,2) once, (2,2,2,2) once, (2,2,3,1) once, and (2,2,3,2) twice.
example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPAboveGF 3)) = 894600 := by
  rw [eval_coeff_kingFlatPOPAboveGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ swapRecords)
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) = 894600 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) = 1278900 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

example : MvPolynomial.eval (weights ∘ (Equiv.swap 0 1 * swapRecords : Equiv.Perm (Fin 4)))
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) = 684600 := by
  rw [eval_coeff_kingFlatPOPBelowGF]
  decide +kernel

-- Client: use the series theorem to move the record-variable exchange into an evaluation.
example : MvPolynomial.eval weights (PowerSeries.coeff 5 (kingFlatPOPAboveGF 3)) =
    MvPolynomial.eval (weights ∘ swapRecords) (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0)) := by
  rw [kingFlatPOPAboveGF_three_eq_rename, PowerSeries.coeff_map]
  exact MvPolynomial.eval_rename (k := ⇑swapRecords) weights
    (PowerSeries.coeff 5 (kingFlatPOPBelowGF 0))

end MetaMathlibExt
