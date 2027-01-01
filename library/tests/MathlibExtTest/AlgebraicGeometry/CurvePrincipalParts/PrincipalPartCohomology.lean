/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalPartCohomology

/-!
# The ranks of both right-derived functors in low degrees
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {M : C.left.Modules}
    {i : M ⟶ rationalFunctions C.left} [Mono i] {d : Point C →₀ ℤ} (h : Presents i d) :
    Module.finrank k (cohomology C.hom M 0) = Module.finrank k (bounded d) ∧
      Module.finrank k (cohomology C.hom M 1) =
        Module.finrank k (restricted C ⧸ principal d) :=
  ⟨h.zeroEquiv.finrank_eq, h.oneEquiv.finrank_eq⟩
