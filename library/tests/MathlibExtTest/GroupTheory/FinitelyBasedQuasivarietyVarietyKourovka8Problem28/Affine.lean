/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Affine

open MathlibExt.GroupTheory.QuasivarietyTests

example (ρ : Assignment) (y : ℕ → ℤ) :
    let w : Word := FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1
    labels (alter ρ 5 y w).v = labels (ρ w).v ∧
      fold 5 (alter ρ 5 y w).g.c = fold 5 (ρ w).g.c :=
  ⟨alter_labels ρ 5 y _, alter_fold ρ 5 y _⟩

example (ρ : Assignment) :
    form ((FreeGroup.of 1)⁻¹) (shifts ρ) = -(ρ (FreeGroup.of 1)).g.d := by
  rw [form_shifts, map_inv, Point.inv_g, Motion.inv_d]
