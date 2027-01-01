/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.OpenDeligneSources
import MathlibExt.AlgebraicGeometry.OpenImmersionKInjectives

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.FourierMukai
open MathlibExt.AlgebraicGeometry.DeligneSymbolModels
open MathlibExt.AlgebraicGeometry.DeterminantPullbackCoherence
open MathlibExt.AlgebraicGeometry.FiniteCoverLocalComparison
open WantedExt.AlgebraicGeometry.DeligneCubicalModels

noncomputable section

variable {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) (C : Cochains X)

-- No boundedness assumption on C or geometric hypothesis on f.
example [C.IsKInjective] : CochainComplex.IsKInjective (pulledComplex (f ⁻¹ᵁ U).ι C) :=
  isKInjective_pullback_of_isOpenImmersion (f ⁻¹ᵁ U).ι C

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  (n : ℕ) (scope : RelativeScope f n) (L : Fin (n+1) → X.Modules)

-- Invertibility is for the specified cochain mate, not just an abstract comparison.
example : IsIso ((openSources f n scope L U).baseChange.cochainMate C) := by
  have (k : ℤ) : IsIso (((openSources f n scope L U).baseChange.cochainMate C).f k) := by
    rw [(openSources f n scope L U).baseChange.component]
    exact isIso_openBaseChangeMap f U _
  exact HomologicalComplex.Hom.isIso_of_components _

-- The empty tensor is included in the degree-zero compatibility.
example : HEq (((openSources f n scope L U).tensor.single ∅).hom.f 0)
    ((openSources f n scope L U).tensor.subset ∅).hom :=
  (openSources f n scope L U).tensor.singleAtZero ∅
