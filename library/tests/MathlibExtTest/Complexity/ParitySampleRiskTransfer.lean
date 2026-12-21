/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParitySampleRiskTransfer
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {R I : Type} [Fintype R] [Nonempty R] [Finite I] [Nonempty I] (gen : R → BoolCube 3)
    (f : BoolCube 3 → ℝ) (g : I → BoolCube 3 → ℝ) (fs : ∀ x, f x = 1 ∨ f x = -1)
    (gs : ∀ i x, g i x = 1 ∨ g i x = -1) (L K : ℝ) (hf : (∑ S, |boolFourierCoeff 3 f S|) ≤ L)
    (hg : ∀ i, (∑ S, |boolFourierCoeff 3 (g i) S|) ≤ K)
    (unbiased : ∀ S : Finset (Fin 3), S.Nonempty → |𝔼 r, cubeChi 3 S (gen r)| ≤ 0) :=
  (parity_sample_risk_transfer gen 0 L K le_rfl unbiased f g fs gs hf hg).1
