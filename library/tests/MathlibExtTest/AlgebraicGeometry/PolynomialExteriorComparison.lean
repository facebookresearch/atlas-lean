/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.PolynomialExteriorComparison
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Tests for the balanced comparison of polynomial and replacement exteriors
-/

open CategoryTheory
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.PolynomialExteriorComparison
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

universe u

variable {k : Type u} [CommRing k] [Algebra ℚ k]

-- The comparison is an isomorphism on cohomology, at every index and in every degree.
example (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k) (D : AffineDRSystem Q)
    (X : DerivedStack Q) (P : PolynomialAlgebraDiagram Q (affineParameterPrestack Q X.functor))
    (S : PolynomialExteriorSpan (N := N) D P) (j) (n : ℤ) :
    IsIso (HomologicalComplex.homologyMap ((polynomialToQA S).app j) n) :=
  have := native_polynomial_exterior_toQA_quasiIso k Q N D X P S j
  inferInstance

-- The exterior comparison itself needs flat one-forms only, not polynomial algebras: for instance
-- it holds for simplicial algebras with formally smooth terms.
example {N : ShuffleAlgebraFunctor k} {A : SAlg k} {F : SimplicialDRModel A}
    (M : PolynomialExteriorModule N A F) (hA : ∀ n, Algebra.FormallySmooth k (A.obj n)) :
    QuasiIso M.formMap :=
  quasiIso_formMap_of_flat M fun n =>
    have := hA n
    inferInstance

/--
info: 'WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted.native_polynomial_exterior_toQA_quasiIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms native_polynomial_exterior_toQA_quasiIso
