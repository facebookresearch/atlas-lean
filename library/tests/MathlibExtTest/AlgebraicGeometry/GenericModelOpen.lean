/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GenericModelOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

-- The actual generic map carries the given integral fibre's generic point
-- to that of the total model.
example {K : Type} [NormedField K] {X : Over (Spec (.of K))} [IsIntegral X.left]
    {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
    (M : ModelTuple K X h d L) (v : DiscreteValuation K)
    (hd : ∀ y : M.scheme, IsDomain (M.scheme.presheaf.stalk y)) :
    letI := model_integral M v hd
    M.genericMap (genericPoint X.left) = genericPoint M.scheme := by
  have := model_integral M v hd
  have := generic_open M v
  exact genericPoint_eq_of_isOpenImmersion M.genericMap
