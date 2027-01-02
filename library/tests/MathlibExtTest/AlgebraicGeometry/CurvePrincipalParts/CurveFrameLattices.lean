/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurveFrameLattices

/-!
# Computing the bounded functions for a tensor square
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {L : C.left.Modules}
    (hL : IsLineBundle L) :
    ∃ d : Point C →₀ ℤ, Represented L d ∧
      Nonempty (cohomology C.hom (power L 2) 0 ≃ₗ[k] bounded (2 • d)) := by
  obtain ⟨d, hd, hp⟩ := represented_powers (C := C) hL
  obtain ⟨i, hi, h⟩ := hp 2
  exact ⟨d, hd, ⟨h.zeroEquiv⟩⟩
