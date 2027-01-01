/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.NonarchimedeanChernModels

/-!
# Valuation residue, divisorial point and model intersection requests

The requests retain the native models and original scalars. Divisorial
points have a discrete valuation guard. These are direct unfinished
construction requests, not completed providers.

The local and global Chern measures, the numerical intersections and the mass
formula are not requested here: they need nef approximations and a
model-boundary class finer than the placewise one, and are left to a separate
development.
Source: Yuan--Zhang, arXiv:2105.13587v9, Section 3.6 and Appendix A.6.2.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicChernModels

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open ModelIntersectionDegrees RelativeDeterminantPairings

variable [FourierMukai.HasDerivedPullbacks.{0}] [FourierMukai.HasDerivedPushforwards.{0}]
  [AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]
  [∀ R : CommRingCat.{0}, BoundedProjectiveDeterminants.ProjectiveSources R]

public def_wanted valuationResidue (K : Type) [NormedField K]
    (h : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) :
    NonarchimedeanChernModels.ValuationResidue K h

public def_wanted modelIntersection (K : Type) [NormedField K] [CompleteSpace K]
    (X : Over (Spec (.of K))) (h : ∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (d : ℕ) (L : Fin d → X.left.Modules)
    (M : NonarchimedeanChernModels.ModelTuple K X h (d+1)
      (Fin.cons (CoherentCurveLinearSeries.structureModule X.left) L)) :
    NonarchimedeanChernModels.ModelIntersectionSource M

end WantedExt.AlgebraicGeometry.AdelicChernModels
