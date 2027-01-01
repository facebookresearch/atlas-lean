/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenCoordinateChiSquareDilution
import Mathlib.Tactic

/-! # Dilution by an unobserved coordinate

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2, p. 169; §6.2.1, Theorem 6.18 and collision analysis, pp. 179–181. Vadhan uses statistical and quadratic distances in extraction. This hidden-index product-mixture calculation is derived here, and does not assert a seeded extractor construction. -/

open MathlibExt.Probability.HiddenCoordinateChiSquareDilution Finset
namespace HiddenCoordinateChiSquareDilutionTest
-- A planted always-true bit has divergence one from a fair bit. Hiding its position
-- uniformly among two independent fair bits halves the divergence.
private noncomputable def q (_ : Bool) : ℝ := 1/2
private def f (b : Bool) : ℝ := if b then 2 else 0
example : (∑ x : Bool → Bool,
    MathlibExt.Probability.FiniteStatisticalDistance.productMass (fun _ : Bool => q) x *
      (ratio q f x - 1) ^ 2) = 1/2 := by
  rw [dilution q f q (by norm_num [q, Fintype.sum_bool])
    (by norm_num [q, f, Fintype.sum_bool]) (by norm_num [q, Fintype.sum_bool])]
  norm_num [q,f,Fintype.sum_bool]
end HiddenCoordinateChiSquareDilutionTest
