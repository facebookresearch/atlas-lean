/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.WaveEquation.UniformStream
import Mathlib.Tactic.NormNum

/-!
# Signed frequencies in a uniform stream

## i. Overview

The laboratory clock advances at a fixed spatial point. Its angular frequency is the
negative time derivative of the phase.

## ii. Key results

The checks recover the two phase derivatives, the rest limit, cancellation by an
opposing stream, and a negative laboratory frequency for a unit wavevector.

## iii. Table of contents

- A. Laboratory observables
- B. Flow along the wavevector axis

## iv. References

- `PhyslibExt.ClassicalMechanics.WaveEquation.UniformStream.doppler_shift`
-/

open PhyslibExt.ClassicalMechanics.WaveEquation.UniformStream
open scoped InnerProductSpace

/-! ## A. Laboratory observables -/

example (U k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (Ω₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    gradient (fun y => ⟪k, y - t • U⟫_ℝ - Ω₀ * t) x = k ∧
      -deriv (fun s => ⟪k, x - s • U⟫_ℝ - Ω₀ * s) t = Ω₀ + ⟪U, k⟫_ℝ := by
  obtain ⟨hx, ht⟩ := doppler_shift U ⟨k, hk⟩ Ω₀ x t
  exact ⟨hx.gradient, (congrArg Neg.neg ht.deriv).trans (neg_neg _)⟩

example (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) (Ω₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    -deriv (fun s => ⟪k, x⟫_ℝ - Ω₀ * s) t = Ω₀ := by
  have h := (doppler_shift 0 ⟨k, hk⟩ Ω₀ x t).2.deriv
  simpa using congrArg Neg.neg h

/-! ## B. Flow along the wavevector axis -/

example (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s => ⟪k, x - s • (-k)⟫_ℝ - ‖k‖ ^ 2 * s) t = 0 := by
  refine (doppler_shift (-k) ⟨k, hk⟩ (‖k‖ ^ 2) x t).2.deriv.trans ?_
  change -(‖k‖ ^ 2 + ⟪-k, k⟫_ℝ) = 0
  rw [inner_neg_left, real_inner_self_eq_norm_sq, add_neg_cancel, neg_zero]

example (k : EuclideanSpace ℝ (Fin 3)) (hk : ‖k‖ = 1)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    -deriv (fun s => ⟪k, x - s • ((-2 : ℝ) • k)⟫_ℝ - s) t = -1 := by
  have hk0 : k ≠ 0 := by
    intro h
    rw [h, norm_zero] at hk
    exact zero_ne_one hk
  have h := (doppler_shift ((-2 : ℝ) • k) ⟨k, hk0⟩ 1 x t).2.deriv
  have hω : (1 : ℝ) + ⟪(-2 : ℝ) • k, k⟫_ℝ = -1 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hk]
    norm_num
  simpa only [one_mul, neg_neg, hω] using congrArg Neg.neg h
