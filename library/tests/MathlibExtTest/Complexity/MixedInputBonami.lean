/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedInputBonami
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Fin 3 → Bool → ℝ) (c : Finset (Fin 3) → ℝ) (d : ∀ S, 2 < S.card → c S = 0)
    (m1 : ∀ i, (𝔼 b, X i b) = 0) (m3 : ∀ i, (𝔼 b, X i b ^ 3) = 0)
    (m4 : ∀ i, (𝔼 b, X i b ^ 4) ≤ 9 * (𝔼 b, X i b ^ 2)^2) :=
  (mixed_input_bonami 3 2 X c d 9 (by norm_num) m1 m3 m4).2
