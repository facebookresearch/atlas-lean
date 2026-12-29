/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.NumericalCurveCones
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import MathlibExt.LinearAlgebra.Matrix.IntegerRowSpan
import MathlibExt.AlgebraicGeometry.RationalDifferentials.LineBundle

/-!
# Finite-dimensionality of the space of numerical curve classes

The real space `N1 X` spanned by the degree functions of the curves on an integral smooth projective
scheme `X` over a field of characteristic zero is finite-dimensional. The field need not be
algebraically closed.

This finiteness is a classical result, usually deduced from the Néron–Severi theorem. The proof
formalized here uses logarithmic differentials and residues on curves instead.

## Main results

* `MathlibExt.AlgebraicGeometry.NumericalCurveCones.finiteDimensional_N1`: the statement over any
  field of characteristic zero.
* `WantedExt.AlgebraicGeometry.MoriConeContractionWanted.numerical_finiteDimensional`: the statement
  over an algebraically closed field of characteristic zero, for a proper projective scheme that is
  smooth of a given relative dimension.

References: S. L. Kleiman, *Toward a numerical theory of ampleness*, Ann. of Math. (2) 84 (1966),
293–344; Kollár–Mori, *Birational Geometry of Algebraic Varieties*.
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.NumericalCurveCones
open MathlibExt.AlgebraicGeometry.ProjectiveLineSystems

universe u

namespace MathlibExt.AlgebraicGeometry.NumericalCurveCones

/-- The degree of a line bundle on a curve does not depend on how its structure morphism is
written. -/
theorem degree_congr {k : Type u} [Field k] {S : Scheme.{u}} {g g' : S ⟶ Spec (.of k)}
    (h : g = g') [IsProperCurve g] [IsProperCurve g'] (L : S.Modules) (hL : IsLineBundle L) :
    degree g L hL = degree g' L hL := by
  subst h; rfl

/-- The real space $N_1(X)$ of numerical curve classes is finite-dimensional, for $X$ an integral
smooth projective scheme over a field $k$ of characteristic zero. Here $N_1(X)$ is the real span of
the functions $L ↦ \deg(L|_C)$ on line bundles, for the curves $C → X$. The field $k$ is not assumed
algebraically closed. This is a classical consequence of the Néron–Severi theorem; see
S. L. Kleiman, *Toward a numerical theory of ampleness*, and Kollár–Mori, *Birational Geometry of
Algebraic Varieties*. -/
public theorem finiteDimensional_N1 {k : Type u} [Field k] [CharZero k] (X : Over (Spec (.of k)))
    [IsIntegral X.left] [Smooth X.hom] (projective : ProjectiveSpace.IsProjective X) :
    FiniteDimensional ℝ (N1 X) := by
  let : Algebra k X.left.functionField :=
    ((X.left.germToFunctionField ⊤).hom.comp (globalScalarMap X.hom)).toAlgebra
  have hf : ∀ c : k, algebraMap k X.left.functionField c =
    X.left.germToFunctionField ⊤ (globalScalarMap X.hom c) := fun _ ↦ rfl
  obtain ⟨r, hr⟩ := exists_nontrivial_combination_of_isProjectiveHom hf projective
  obtain ⟨p, hp, hdeg⟩ := exists_isLocallyConstantModRegular_lineBundle hf
  refine Matrix.finiteDimensional_span_range_intCast (k := k) (n := r + 1)
    (fun (C : Curve X) (L : LineBundle X.left) ↦ degree C.source.hom
      ((Scheme.Modules.pullback C.map.left).obj L.val) (L.2.pullback C.map.left)) fun L ↦ ?_
  obtain ⟨c, hc, w, hw⟩ := hr (fun j ↦ p (L j)) fun j ↦ hp (L j)
  refine ⟨c, hc, fun C ↦ ?_⟩
  have hC : C.map.left ≫ X.hom = C.source.hom := Over.w C.map
  have : IsProperCurve (C.map.left ≫ X.hom) := by rw [hC]; infer_instance
  rw [← hdeg c L w hw C.map.left]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [degree_congr hC]

end MathlibExt.AlgebraicGeometry.NumericalCurveCones

namespace WantedExt.AlgebraicGeometry.MoriConeContractionWanted

/-- The real space $N_1(X)$ of numerical curve classes is finite-dimensional, for $X$ an integral,
proper and projective $k$-scheme smooth of relative dimension $n$ over an algebraically closed field
$k$ of characteristic zero. Here $N_1(X)$ is the real span of the functions $L ↦ \deg(L|_C)$ on line
bundles, for the curves $C → X$. -/
@[nolint unusedArguments] -- `IsAlgClosed k` and `IsProper X.hom` are part of the statement.
public theorem numerical_finiteDimensional (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (.of k))) [IsIntegral X.left] [IsProper X.hom]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom]
    (projective : ProjectiveSpace.IsProjective X)
    : FiniteDimensional ℝ (N1 X) :=
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  finiteDimensional_N1 X projective

end WantedExt.AlgebraicGeometry.MoriConeContractionWanted
