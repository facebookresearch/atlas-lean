/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.PrincipalPartQuotient

/-!
# Detecting integral principal parts in the sheaf cokernel
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.RationalFunctionModules
open MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

example {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left] {M : C.left.Modules}
    {i : M ⟶ rationalFunctions C.left} [Mono i] {d : Point C →₀ ℤ} (h : Presents i d)
    (z : C.left.functionField) :
    (cokernel.π i).app ⊤ (rationalSection C.left z) = 0 ↔
      ∀ x : Point C, z ∈ lattice x (-d x) := by
  rw [← h.quotientEquiv_diagonal]
  exact (map_eq_zero_iff h.quotientEquiv h.quotientEquiv.injective).trans
    ((Submodule.Quotient.mk_eq_zero _).trans mem_box)
