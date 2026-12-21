/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MultiplicativePolynomialNoise

@[expose] public section

open MvPolynomial ProbabilityTheory

-- For a measured coordinate X, the first-order scale is |a|, including zero at a = 0.
example (a : ℝ) : (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun z =>
    deriv (fun ε : ℝ => eval (fun i => (1 + ε * z i) * a) (X 0)) 0) =
      gaussianReal 0 (a ^ 2).toNNReal := by
  rw [map_deriv_eval_multiplicative_noise (X (0 : Fin 1)) (fun _ => a)]
  simp [EuclideanSpace.norm_sq_eq]
