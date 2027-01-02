/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.LinePowerIndex

/-!
# A section bound for every power of a degree-zero line bundle
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))}
    [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (L : C.left.Modules) (hL : IsLineBundle L) (h : degree C.hom L hL = 0) (n : ℕ) :
    Module.finrank k (cohomology C.hom (power L n) 0) ≤ 1 :=
  sections_le_one (C := C) (hL.power n) (by rw [power_degree C hL, h, mul_zero])
