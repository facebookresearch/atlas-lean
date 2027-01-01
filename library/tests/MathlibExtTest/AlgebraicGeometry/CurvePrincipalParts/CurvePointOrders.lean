/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurvePointOrders

/-!
# Representing consecutive orders at a closed point
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))}
    [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (x : Point C) (n : ℤ) :
    ∃ t : C.left.functionField, Scheme.ord t x.val = n ∧
      ∀ z ∈ lattice x n, ∃ c : k, z - c • t ∈ lattice x (n + 1) := by
  obtain ⟨t, ht, rfl⟩ := exists_order x n
  exact ⟨t, rfl, fun _ => cancel_leading x ht⟩
