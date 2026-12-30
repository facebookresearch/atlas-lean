/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.FiniteExtensionClosedImage
public import MathlibExt.AlgebraicGeometry.AdelicFinitePointPlaceFactors
public import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModelsFrameIndependent

/-!
# Finite-point norm construction requests

Outputs retain the actual closed image, determinant norm line, completed
tensor factors, original fibre vectors and paired model sequences. The
vector height is the norm-line class divided by its actual residue degree.
Source: Yuan--Zhang, arXiv:2105.13587v9, Sections 3.4 and 5.3.1.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory _root_.AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.AdelicSemipositiveClosures
open MathlibExt.AlgebraicGeometry.FinitePointNormLines
open MathlibExt.AlgebraicGeometry.AdelicPicardVectors
open MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels

/-- The constructed target is the actual determinant norm line with source-normalized model norms. -/
public def_wanted normModels (K E : Type) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (A : AdelicField K)
    (X : Over (Spec (.of K))) (G : GroundBase (K := K))
    (M : LineObject (A := A) (X := X) G) (x : ClosedPoint (K := K) (E := E) X)
    (D : PlaceFactors (E := E) A) (b : Basis Unit E (pointFibre M.line x.map)) :
    NormResult D x G M b

end WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
