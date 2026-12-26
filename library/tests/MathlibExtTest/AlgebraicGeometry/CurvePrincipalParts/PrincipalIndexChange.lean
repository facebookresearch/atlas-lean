/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalIndexChange

/-!
# Decreasing a single divisor coefficient
-/

open CategoryTheory AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))} [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] (x : Point C) :
    let d := Finsupp.single x (-1 : ℤ)
    (finrank k (bounded d) : ℤ) - finrank k (restricted C ⧸ principal d) =
      -(finrank k (restricted C ⧸ principal (0 : Point C →₀ ℤ)) : ℤ) := by
  intro d
  rw [principal_index]
  unfold d
  rw [Finsupp.degree_single]
  omega
