/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RegularRationalFunctions

@[expose] public noncomputable section

/-!
# Poles along the zeros of a function

On an integral scheme, a rational function regular on the basic open subset `D(t)` of an affine open
subset `U` becomes regular on `U` after multiplication by a power of `t`.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory TopologicalSpace Opposite
open _root_.AlgebraicGeometry

universe u

variable {Y : Scheme.{u}} [IsIntegral Y]

-- **Clearing poles along the zeros of a function.** On an integral scheme, let `t` be a function on
-- a nonempty affine open set `U` and `z` a rational function regular on `D(t)`. Then `t ^ m z` is
-- regular on `U` for some `m`.
theorem IsRegularOn.exists_pow_mul {U : Y.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (t : Γ(Y, U)) {z : Y.functionField} (hz : IsRegularOn (Y.basicOpen t) z) :
    ∃ m : ℕ, IsRegularOn U (Y.germToFunctionField U t ^ m * z) := by
  by_cases hne : Nonempty (Y.basicOpen t)
  · obtain ⟨h, rfl⟩ := hz hne
    have := hU.isLocalization_basicOpen t
    obtain ⟨⟨a, ⟨_, ⟨m, rfl⟩⟩⟩, ha⟩ :=
      IsLocalization.surj (Submonoid.powers t) (S := Γ(Y, Y.basicOpen t)) h
    refine ⟨m, fun _ ↦ ⟨a, ?_⟩⟩
    have hle : Y.basicOpen t ≤ U := Y.basicOpen_le t
    have halg : ∀ x : Γ(Y, U), algebraMap Γ(Y, U) Γ(Y, Y.basicOpen t) x =
        Y.presheaf.map (homOfLE hle).op x := fun x ↦ rfl
    have e := congrArg (Y.germToFunctionField (Y.basicOpen t)) ha
    simp only [map_mul, map_pow, halg] at e
    rw [← germToFunctionField_map hle a, ← e, mul_comm, germToFunctionField_map hle t]
  · refine ⟨1, fun _ ↦ ⟨0, ?_⟩⟩
    have ht : t = 0 := by
      by_contra ht
      apply hne
      have := (basicOpen_eq_bot_iff t).not.mpr ht
      obtain ⟨y, hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp this
      exact ⟨⟨y, hy⟩⟩
    rw [ht, map_zero, pow_one, zero_mul]

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
