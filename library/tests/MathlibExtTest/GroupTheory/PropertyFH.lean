/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PropertyFH
import MathlibExt.Geometry.Euclidean.DiscreteIsometryGroups.Basic
import Mathlib.Topology.Instances.Int

/-!
# Tests for property (FH)

The trivial group has property (FH), and the integers, as the discrete group `Multiplicative ℤ`, do
not.
-/

namespace MathlibExtTest.GroupTheory.PropertyFH

open MathlibExt.GroupTheory

/-- The trivial group has property (FH). -/
example : HasPropertyFH Unit := by
  rw [hasPropertyFH_iff]
  intro H _ _ _ α _
  -- its one element acts as the identity, which fixes every point
  refine ⟨0, fun g => ?_⟩
  rw [show g = 1 from rfl, map_one]
  rfl

/-- The integers do not have property (FH). -/
example : ¬ HasPropertyFH (Multiplicative ℤ) := by
  -- the translations `x ↦ n + x` of the real line fix no point
  intro h
  obtain ⟨v₀, hv₀⟩ := hasPropertyFH_iff.mp h ℝ
    ((AffineIsometryEquiv.constVAddHom ℝ).comp (AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)))
    fun _ => continuous_of_discreteTopology
  have h1 := hv₀ (Multiplicative.ofAdd 1)
  simp only [MonoidHom.coe_comp, Function.comp_apply, AffineIsometryEquiv.constVAddHom_apply,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, Int.coe_castAddHom, Int.cast_one,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add] at h1
  linarith

end MathlibExtTest.GroupTheory.PropertyFH
