/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianMomentProjection

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped NNReal

-- For a standardized non-Gaussian source, changing only the mean to two costs two nats.
example (p : ℝ → ℝ) (hp : ∀ᵐ x, 0 ≤ p x) (pi : Integrable p) (pn : ∫ x, p x = 1)
    (xi : Integrable (fun x => p x * x)) (mean : ∫ x, p x * x = 0)
    (vi : Integrable (fun x => p x * x^2)) (var : ∫ x, p x * x^2 = 1)
    (ent : Integrable (fun x => p x * log (p x))) :
    (∫ x, p x * log (p x / gaussianPDFReal 2 1 x)) -
      (∫ x, p x * log (p x / gaussianPDFReal 0 1 x)) = 2 := by
  have h := (gaussian_moment_projection p hp pi pn xi 0 mean 1 (by norm_num)
    (by simpa using vi) (by simpa using var) ent 2 1 (by norm_num)).1
  norm_num at h; exact h
