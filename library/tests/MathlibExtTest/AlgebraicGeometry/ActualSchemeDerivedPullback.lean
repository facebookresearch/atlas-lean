/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ActualSchemeDerivedPullback

open CategoryTheory AlgebraicGeometry Scheme.Modules
open MathlibExt.AlgebraicGeometry.SchemeDerivedCotangentPullbacks
open WantedExt.AlgebraicGeometry.VirtualLocalizationSources

noncomputable section

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{0}} (f : Y ⟶ X) (K : CochainComplex X.Modules ℤ)

-- The result uses the original derived functor and counit with no auxiliary hypothesis.
example : (derivedPullback f (actual_scheme_derived_pullback X Y f)).IsLeftDerivedFunctor
    (derivedPullbackCounit f (actual_scheme_derived_pullback X Y f))
    (HomologicalComplex.quasiIso X.Modules (.up ℤ)) := by
  have := (actual_scheme_derived_pullback X Y f).hasLeftDerived
  unfold derivedPullback derivedPullbackCounit
  infer_instance

example : StalkwiseKProjective (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj
    ((locallySemifree X).obj K)) :=
  (stalkwiseKProjective_locallySemifree K).pullback f

example (h : StalkwiseKProjective K) : QuasiIso
    (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).map
      ((locallySemifreeπ X).app K)) := by
  have := quasiIso_locallySemifreeπ X K
  exact quasiIso_pullback_of_stalkwiseKProjective f _ (stalkwiseKProjective_locallySemifree K) h
