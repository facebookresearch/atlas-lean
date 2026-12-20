/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.FiniteConstantGroupGeometry

/-!
# Tests for the finite constant group in product coordinates
-/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.MotivicFinitePermutationModels
open WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted
open scoped MonObj

variable (k H : Type) [Field k] [Group H] [Fintype H]

example : IsFinite (constantScheme (k := k) (H := H)).hom ∧
    Etale (constantScheme (k := k) (H := H)).hom := by
  let := finiteConstantGroup k H
  exact ⟨inferInstance, inferInstance⟩

-- Multiplying evaluation points at inverse indices gives evaluation at the identity.
example (a : H) : letI := finiteConstantGroup k H
    constantPoint (k := k) a * constantPoint (k := k) a⁻¹ = constantPoint (k := k) (1 : H) := by
  let C := finiteConstantGroup k H
  calc
    _ = constantPoint (k := k) (a * a⁻¹) := C.multiplication a a⁻¹
    _ = _ := by rw [mul_inv_cancel]

#print axioms WantedExt.AlgebraicGeometry.MotivicPermutationBundleWanted.finiteConstantGroup

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.FiniteConstantGroupGeometry
