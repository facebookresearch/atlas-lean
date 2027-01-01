/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ModelIntegerDVR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

-- The actual residue ideal is the maximal ideal of the constructed DVR.
example {K : Type} [NormedField K] (h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (v : DiscreteValuation K) (V : ValuationResidue K h) :
    letI := integer_dvr h V v
    IsLocalRing.maximalIdeal (integerRing K h) = Ideal.span {baseParameter h v} := by
  have := integer_dvr h V v
  exact (IsLocalRing.eq_maximalIdeal V.maximal).symm.trans (residue_ideal h v V)

example {K : Type} [NormedField K] (h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (v : DiscreteValuation K) (x : K) :
    ∃ n : ℕ, ∃ a : integerRing K h, x * v.uniformizer ^ n = a.val := by
  have := integer_away h v
  exact IsLocalization.Away.surj (baseParameter h v) x
