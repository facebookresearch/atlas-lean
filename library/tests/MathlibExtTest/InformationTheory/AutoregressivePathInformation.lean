/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.AutoregressivePathInformation

open InformationTheory Real MeasureTheory ProbabilityTheory

-- Two observations from zero: the path laws differ by `(a - b) ^ 2 / 2`.
example (a b : ℝ) : klDiv (pathLaw a 2) (pathLaw b 2) = ENNReal.ofReal ((a - b) ^ 2 / 2) := by
  have h := (autoregressive_path_information 2 a b).1
  norm_num [Finset.sum_range_succ] at h
  exact h

-- Three observations: the coefficient is `2 + a ^ 2`, in both the nested and the source form.
example (a b : ℝ) :
    klDiv (pathLaw a 3) (pathLaw b 3) = ENNReal.ofReal ((a - b) ^ 2 * (2 + a ^ 2) / 2) := by
  have h := (autoregressive_path_information 3 a b).1
  norm_num [Finset.sum_range_succ] at h
  convert h using 3
  ring

example (a : ℝ) :
    ∑ t ∈ Finset.Ico 1 (3 : ℕ), a ^ (2 * t - 2) * ((3 : ℝ) - (t : ℝ)) = 2 + a ^ 2 := by
  have h := (autoregressive_path_information 3 a a).2
  norm_num [Finset.sum_range_succ] at h
  rw [← h]; ring

-- The nested log-ratio integral over three steps has second derivative `2 + a ^ 2`.
example (a b : ℝ) :
    let V := fun b : ℝ => Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 0) (fun _ f x =>
      ∫ y, log (gaussianPDFReal (a * x) 1 y / gaussianPDFReal (b * x) 1 y) +
        f y ∂gaussianReal (a * x) 1) 3 0
    HasDerivAt (deriv V) (2 + a ^ 2) b := by
  have h := (iterated_log_ratio_integral 3 a).2.2 b
  norm_num [Finset.sum_range_succ] at h
  convert h using 1
  ring
