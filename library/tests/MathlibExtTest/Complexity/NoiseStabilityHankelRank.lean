/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoiseStabilityHankelRank
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

open Matrix

example {n : ℕ} (f : BoolCube n → ℝ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (k : Fin (n + 1)) (missing : (∑ S : Finset (Fin n) with S.card = k.val,
      boolFourierCoeff n f S ^ 2) = 0) :
    (Matrix.of fun i j : Fin (n+1) => boolNoiseStab (r ^ (i.val+j.val)) f).det = 0 := by
  rw [(noise_stability_hankel_rank r hr f).2]
  exact mul_eq_zero_of_left (prod_eq_zero (mem_univ k) missing) _
