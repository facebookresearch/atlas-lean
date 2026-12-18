/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AmplifySmallBias

open BooleanCube Finset
open scoped BigOperators

-- The first nontrivial convolution, two draws from the same density, squares the bias bound.
example {n : ℕ} (φ : BoolCube n → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hn : ∀ x, 0 ≤ φ x)
    (hm : (𝔼 x, φ x) = 1) (hb : ∀ S : Finset (Fin n), S ≠ ∅ → |boolFourierCoeff n φ S| ≤ ε)
    (S : Finset (Fin n)) (hne : S ≠ ∅) : |boolFourierCoeff n (boolConv φ φ) S| ≤ ε ^ 2 :=
  (convolution_power_bias φ hε hn hm hb 1).2.2 S hne
