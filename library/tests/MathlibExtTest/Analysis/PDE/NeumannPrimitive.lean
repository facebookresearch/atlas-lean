/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannPrimitive

/-!
# Vanishing backward derivative

On a unit interval, testing up to the final time rules out a nonzero
constant when the weak derivative is zero.
-/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.NeumannCylinder.Neumann

example {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (h : ∀ a, TimeTest (Ioi 0) a → (∫ t in Ioo 0 1, deriv a t * f t) = 0) :
    f =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
  have he := time_test_primitive one_pos hf (integrable_zero ℝ ℝ _)
    (fun b hb => by simpa using h b hb)
  filter_upwards [he] with t ht
  simpa [later] using ht
