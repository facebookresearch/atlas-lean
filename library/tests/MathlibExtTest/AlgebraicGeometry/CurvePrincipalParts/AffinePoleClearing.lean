/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.AffinePoleClearing

/-!
# Clearing all principal parts on an affine curve
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))} [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
    (hu : IsAffineOpen (⊤ : C.left.Opens)) (v : restricted C) :
    ∃ z, v - diagonal C z ∈ box (0 : Point C →₀ ℤ) := by
  obtain ⟨z, hz⟩ := clear_affine hu v
  refine ⟨z, mem_box.mpr fun x => ?_⟩
  simp only [Finsupp.zero_apply, neg_zero]
  exact hz x trivial
