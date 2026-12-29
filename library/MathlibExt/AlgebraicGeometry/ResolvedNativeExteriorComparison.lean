/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorComparison
public import MathlibExt.AlgebraicGeometry.DerivedArtinAtlasModels
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Homology
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew
public import MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Transport

/-!
# Resolved native exterior comparison

Let `k` be a commutative ℚ-algebra, `Q` an algebra replacement functor, `N` a shuffle
algebra functor and `D` an affine de Rham system for `Q`. For a simplicial commutative
`k`-algebra `A`, fix a resolved cotangent module over the coefficients of `Q(A)`, a
derived tensor model with a unit whose underlying module is the regular module,
a coherence model, a module exterior square and a normalized wedge on the forms of `A`.
Every resolved exterior form comparison for these data is a quasi-isomorphism. The
normalization equation and the two splittings restrict the shuffle comparison on
tensor squares to the exterior comparison.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedArtinAtlasModels
open MathlibExt.AlgebraicGeometry.DerivedStackFibreModels
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedCotangentDifferentials
open MathlibExt.AlgebraicGeometry.DerivedMonoidalCoherenceModels
open MathlibExt.AlgebraicGeometry.DerivedSymplecticContractions
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.AlgebraicGeometry.DerivedCoefficientDualModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedCoherentExteriorDiagrams
open MathlibExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorComparison
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.Algebra.Homology.WeightedNegativeCyclicDiagrams

universe u

/-- Let `k` be a commutative ℚ-algebra, `Q` an algebra replacement functor, `N` a shuffle
algebra functor, `D` an affine de Rham system for `Q`, and `A` a simplicial commutative
`k`-algebra. Fix a resolved cotangent module `P` for `N, D, A`, a derived tensor model `T` over
the coefficients of `Q(A)`, a unit with underlying module equal to the regular module, a
coherence model `B`, an exterior square `E` of `P.module`, and a normalized wedge `W` on
`D.forms A`. For every resolved exterior form comparison `C` with these data, `C.map` is a
quasi-isomorphism. -/
theorem resolved_native_exterior_form_comparison_quasiIso
    (k : Type u) [CommRing k] [Algebra ℚ k]
    (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k) (D : AffineDRSystem Q)
    (A : SAlg k) (P : ResolvedCotangentModule N D A)
    (T : DerivedTensorModel (coefficientCategory N (Q.functor.obj A)) PUnit.unit)
    (unit : DGDerivedModules k (coefficientCategory N (Q.functor.obj A)))
    (unit_eq : unit.obj = regularModule (coefficientCategory N (Q.functor.obj A)) PUnit.unit)
    (B : CoherenceModel (coefficientCategory N (Q.functor.obj A)) PUnit.unit T unit unit_eq)
    (E : ModuleExteriorSquare (coefficientCategory N (Q.functor.obj A)) PUnit.unit T unit unit_eq B P.module)
    (W : NormalizedFormWedge (D.forms A)) (C : ResolvedExteriorFormComparison N D A P T unit unit_eq B E W) :
    QuasiIso C.map := by
  refine MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.quasiIso_of_splittings
    (MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew.inc E)
    (MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew.proj E)
    _ _ _ C.map
    (MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms.transport_quasiIso P T)
    (MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew.sectionHomotopy E)
    (MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms.alternating_project
      (D.forms A)) ?_
    (MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms.transport_project C)
  refine ((MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Skew.projectorHomotopy
    E).compRight _).trans (Homotopy.ofEq ?_)
  rw [MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms.project_alternating,
    Linear.smul_comp, Linear.comp_smul, Preadditive.sub_comp, Preadditive.comp_sub,
    Category.id_comp, Category.comp_id,
    MathlibExt.AlgebraicGeometry.ResolvedNativeExteriorComparison.Forms.transport_swap]

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
