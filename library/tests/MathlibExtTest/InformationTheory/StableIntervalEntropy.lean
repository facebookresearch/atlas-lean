/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StableIntervalEntropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open MeasureTheory Real

example (f : ℝ → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf : Integrable f)
    (hf₁ : (∫ x, f x) = 1) (he : Integrable (fun x => f x * log (f x)))
    (hd : Integrable (fun x => f x * max (|x|-(1/2:ℝ)) 0))
    (hle : (∫ x, f x * max (|x|-(1/2:ℝ)) 0) ≤ 1/10000) :
    -(∫ x, f x * log (f x)) ≤ 1/20 := by
  have h := ((InformationTheory.stable_interval_entropy
    (b := (1/2:ℝ)) (by norm_num)).1 (1/10000) (by norm_num)).2
      (1/100) (by norm_num) (-(∫ x, f x * log (f x)))
      ⟨f, hf₀, hf, hf₁, he, hd, hle, rfl⟩
  have hlog := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 26/25)
  norm_num at h hlog ⊢
  linarith only [h, hlog]
