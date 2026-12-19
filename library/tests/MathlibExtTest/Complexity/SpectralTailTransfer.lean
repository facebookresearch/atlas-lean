/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpectralTailTransfer
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {n : ℕ} (a : Finset (Fin n) → ℝ) (K : Finset (Finset (Fin n)))
    (X Y : Fin n → Bool → ℝ) (mx : ∀ i, (𝔼 b, X i b) = 0) (my : ∀ i, (𝔼 b, Y i b) = 0)
    (vx : ∀ i, (𝔼 b, X i b^2) = 1) (vy : ∀ i, (𝔼 b, Y i b^2) = 1) :=
  (spectral_tail_transfer X Y a K mx vx my vy (fun x => x) 1 zero_le_one
    (fun s t => by simp)).2.2
