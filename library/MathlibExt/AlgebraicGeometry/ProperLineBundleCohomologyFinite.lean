/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
import MathlibExt.Algebra.Homology.Embedding.MapExtend
import MathlibExt.AlgebraicGeometry.CoherentEuler.Finiteness
import MathlibExt.AlgebraicGeometry.CoherentEuler.ResolutionCohomology
import MathlibExt.AlgebraicGeometry.CoherentEuler.Twist

/-!
# Finite-dimensional cohomology of line bundles on proper schemes

For a proper scheme over a field, the cohomology of a line bundle and of the structure sheaf is
finite-dimensional in degrees zero and one. No projectivity, reducedness or dimension hypothesis
is made.

Only the main theorem is public; the auxiliary theorem is private to this module.
-/

set_option autoImplicit false

namespace WantedExt.AlgebraicGeometry.HermitianModels

open CategoryTheory MonoidalCategory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ModulesCohomology

/-- Let $k$ be a field, $f : Y \to \operatorname{Spec} k$ a proper morphism, $L$ a line bundle on
$Y$ and $n$ a natural number. Then the cohomology group $H^n(Y, L)$, computed as a right derived
functor of global sections with the $k$-module structure given by $f$, is finite-dimensional over
$k$. -/
theorem finiteDimensional_cohomology {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] {L : Y.Modules} (hL : IsLineBundle L) (n : ℕ) :
    FiniteDimensional k (cohomology f L n) := by
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have hc : IsCoh L := (isCoh_structureModule.twist hL).of_iso (ρ_ L)
  have := (finCoh_of_isProper f hc).1 n
  let I := InjectiveResolution.of L
  -- Extending the complex of global sections by zero to negative degrees keeps `Hⁿ` for `n ≥ 0`.
  let e₁ : cohomology f L n ≅ (secComplex f I).homology n :=
    I.isoRightDerivedObj (sectionsFunctor f) n ≪≫
      (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat rfl).symm ≪≫
      HomologicalComplex.homologyMapIso (((sectionsFunctor f).mapHomologicalComplexExtendIso
        ComplexShape.embeddingUpNat).app I.cocomplex) n
  obtain ⟨e₂⟩ := nonempty_homology_secComplex f I n
  exact .equiv (e₁.toLinearEquiv.trans e₂).symm

/-- Finiteness of coherent cohomology in degrees $0$ and $1$: let $k$ be a field,
$f : Y \to \operatorname{Spec} k$ a proper morphism and $L$ a line bundle on $Y$. Then the
cohomology groups $H^0(Y, L)$, $H^1(Y, L)$, $H^0(Y, \mathcal{O}_Y)$ and $H^1(Y, \mathcal{O}_Y)$,
computed as right derived functors of global sections with the $k$-module structure given by $f$,
are finite-dimensional over $k$. -/
public theorem geometricCurveFinite {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (L : Y.Modules) (hL : IsLineBundle L) :
    FiniteDimensional k (cohomology f L 0) ∧ FiniteDimensional k (cohomology f L 1) ∧
      FiniteDimensional k (cohomology f (structureModule Y) 0) ∧
        FiniteDimensional k (cohomology f (structureModule Y) 1) := by
  have h {M : Y.Modules} (hM : IsLineBundle M) := finiteDimensional_cohomology f hM
  exact ⟨h hL 0, h hL 1, h (isLineBundle_structureModule Y) 0, h (isLineBundle_structureModule Y) 1⟩

end WantedExt.AlgebraicGeometry.HermitianModels
