/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DivisorialPointAssembly

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelLineMetrics NonarchimedeanChernModels DivisorialModels

open SchemeComponentIntersectionModels WantedExt.AlgebraicGeometry.AdelicChernModels

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]

example {K : Type} [NormedField K] [CompleteSpace K] {X : Over (Spec (.of K))}
    [IsIntegral X.left] {h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖}
    {d : ℕ} {L : Fin d → X.left.Modules} (M : ModelTuple K X h d L)
    (normal : ∀ y : M.scheme, IsDomain (M.scheme.presheaf.stalk y) ∧
      IsIntegrallyClosed (M.scheme.presheaf.stalk y))
    (V : ValuationResidue K h) (S : SpecialComponents M V) (v : DiscreteValuation K)
    (C : Component (specialFibre M V).left) :
    let P := divisorialPoints K X h d L M normal V S v C
    P.point.val.absoluteValue (P.fraction P.localUniformizer) ^
      (componentLength (S.components.frame C)).toNat = ‖v.uniformizer‖ := by
  intro P
  have hpos : 0 < componentLength (S.components.frame C) := Module.length_pos
  rw [P.uniformizerNorm]
  exact Real.rpow_inv_natCast_pow v.positive.le
    (ENat.toNat_pos hpos.ne' (S.components.lengthFinite C)).ne'
