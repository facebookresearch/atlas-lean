/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.FinitePrincipalWindow
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurveFrameLattices

/-!
# Finiteness for the first cohomology of the structure module
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] [IsAlgClosed k] (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] :
    Module.Finite k (cohomology C.hom (structureModule C.left) 1) := by
  obtain ⟨_, _, h⟩ := represented_zero C
  have := finite_principal_zero C
  exact Module.Finite.of_injective h.oneEquiv.toLinearMap h.oneEquiv.injective
