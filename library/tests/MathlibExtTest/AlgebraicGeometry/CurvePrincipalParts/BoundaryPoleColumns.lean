/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.BoundaryPoleColumns

/-!
# Realizing one order in a boundary interval
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))}
    [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    {U : C.left.Opens} [Nonempty U] (hU : IsAffineOpen U) :
    ∃ l : ℕ → Point C → ℤ, ∀ x m, l (m + 1) x < l m x →
      ∃ z : C.left.functionField, Scheme.ord z x.val = l (m + 1) x ∧
        ∀ y : Point C, y.val ∈ U → y ≠ x → 0 ≤ Scheme.ord z y.val := by
  obtain ⟨l, hu, _, _, h⟩ := boundary_columns hU
  refine ⟨l, fun x m hx => ?_⟩
  obtain ⟨z, _, hz, h'⟩ := h m x _ le_rfl hx
  exact ⟨z, hz, fun y hy hn => (hu m y hy).ge.trans (h' y hn)⟩
