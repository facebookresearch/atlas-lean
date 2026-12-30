/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Diffusion.Frozen

open MathlibExt.Probability.Diffusion

-- With constant covariance and zero drift the frozen kernel has no residual.
example (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.PosDef) {s : ℝ} (hs : 0 < s) (x y : Fin 3 → ℝ) :
    Frozen.residual A A 0 s x y = 0 := by
  rw [Frozen.residual, (Frozen.heat hA hs x y).deriv]
  simp
