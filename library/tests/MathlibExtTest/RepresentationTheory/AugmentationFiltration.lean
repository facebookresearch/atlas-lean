/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Ring.Int.Units
import MathlibExt.RepresentationTheory.AugmentationFiltration

/-!
# Tests for the augmentation filtration of a representation
-/

namespace MathlibExtTest.RepresentationTheory.AugmentationFiltration

open MathlibExt.RepresentationTheory

/-- The units of the integers acting on the integers by multiplication. -/
private def sign : Representation ℤ ℤˣ ℤ := DistribMulAction.toModuleEnd ℤ ℤ

private theorem sign_apply (u : ℤˣ) (v : ℤ) : sign u v = u * v := rfl

-- For a trivial action the terms of the filtration consist of the multiples of the powers of `a`.
example (a x : ℤ) (k : ℕ) :
    x ∈ (augmentationFiltration a (⊤ : Subrepresentation (1 : Representation ℤ Unit ℤ))
      k).toSubmodule ↔ a ^ k ∣ x := by
  induction k generalizing x with
  | zero => exact ⟨fun _ ↦ by simp, fun _ ↦ trivial⟩
  | succ k ih =>
    rw [augmentationFiltration_succ]
    constructor
    · intro hx
      have hle : augmentationStep a (1 : Representation ℤ Unit ℤ)
          (augmentationFiltration a (⊤ : Subrepresentation (1 : Representation ℤ Unit ℤ))
            k).toSubmodule ≤ Ideal.span {a ^ (k + 1)} := by
        refine augmentationStep_le_iff.mpr ⟨fun v hv ↦ ?_, fun _ v _ ↦ by simp⟩
        rw [Ideal.mem_span_singleton, pow_succ', smul_eq_mul]
        exact mul_dvd_mul_left a ((ih v).mp hv)
      exact Ideal.mem_span_singleton.mp (hle hx)
    · rintro ⟨y, rfl⟩
      rw [pow_succ', mul_assoc]
      exact smul_mem_augmentationStep ((ih _).mpr (dvd_mul_right _ _))

-- The action contributes to the filtration: with scalar three every term is the whole group,
-- because the vectors `3 * v` and `-v - v` generate it.
example (k : ℕ) : augmentationFiltration 3 (⊤ : Subrepresentation sign) k = ⊤ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine top_unique fun v _ ↦ ?_
    change v ∈ (augmentationFiltration 3 (⊤ : Subrepresentation sign) (k + 1)).toSubmodule
    rw [augmentationFiltration_succ, ih]
    have h1 := smul_mem_augmentationStep (a := 3) (ρ := sign)
      (N := (⊤ : Subrepresentation sign).toSubmodule) (v := v) trivial
    have h2 := sub_mem_augmentationStep (a := 3) (ρ := sign)
      (N := (⊤ : Subrepresentation sign).toSubmodule) (v := v) trivial (-1)
    have h3 := add_mem h1 h2
    have he : (3 : ℤ) • v + (sign (-1) v - v) = v := by
      rw [sign_apply, smul_eq_mul, Units.val_neg, Units.val_one]
      ring
    rwa [he] at h3

-- The filtration of a subrepresentation starts with the subrepresentation and decreases.
example (N : Subrepresentation sign) (k : ℕ) : augmentationFiltration 2 N k ≤ N :=
  augmentationFiltration_antitone N k.zero_le

end MathlibExtTest.RepresentationTheory.AugmentationFiltration
