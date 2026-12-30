/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.SymbolFieldEvaluation

open CategoryTheory MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants GlobalBoundedDeterminantModels CanonicalKoszulDeterminants

-- Two evaluations of the same total model can use different localization covers.
set_option linter.concreteInstances false in
example [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
    [∀ R : CommRingCat.{0}, ProjectiveSources R]
    {K : Type} [Field K] (I : DeterminantSources) {m : ℕ}
    {Q : Finset (Fin m) → Complex K} (M : TotalTermModel K Q)
    (a : ∀ i, Function.Surjective (boundaryMap K M.complex i))
    (S U : CanonicalEvaluation (R₀ := .of K) I Q M.complex M.assembly) :
    S.value = U.value := by
  exact S.value_eq_of_det_one U a (Iso.refl _) (fun i ↦ by simp)
