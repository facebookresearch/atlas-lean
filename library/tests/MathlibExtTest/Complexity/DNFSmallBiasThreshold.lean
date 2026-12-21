/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DNFSmallBiasThreshold
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {R : Type*} [Fintype R] [Nonempty R] (mask : R → Finset (Fin n))
    (A : Fin 2 → Finset (Fin n)) (z : Fin 2 → BoolCube n) (x : BoolCube n)
    (h : ∀ D : Finset (Fin n), D.Nonempty →
      |𝔼 r, ∏ i ∈ D, (if i ∈ mask r then (-1:ℝ) else 1)| ≤ 1/8) :=
  (dnf_small_bias_threshold mask A z (1/8) (by norm_num) (by norm_num) h x).2
