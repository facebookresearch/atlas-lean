/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GenericResidueFraction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

example {K : Type} [NormedField K] {X : Over (Spec (.of K))}
    {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖} {d : ℕ} {L : Fin d → X.left.Modules}
    (M : ModelTuple K X h d L) [IsIntegral X.left] [IsIntegral M.scheme]
    (v : DiscreteValuation K) (y : M.scheme) :
    baseToStalk M.structureMap y (baseParameter h v) ≠ 0 := by
  obtain ⟨E, hE, _⟩ := generic_fraction M v y
  let f := E.toRingHom.comp (algebraMap (M.scheme.presheaf.stalk y) M.scheme.functionField)
  intro he
  have hs := fraction_scalars M y _ f hE (baseParameter h v)
  rw [he, map_zero] at hs
  exact ((map_ne_zero (BerkovichAnalytification.scalarMap K X (genericPoint X.left))).mpr
    (norm_pos_iff.mp v.positive)) hs.symm
