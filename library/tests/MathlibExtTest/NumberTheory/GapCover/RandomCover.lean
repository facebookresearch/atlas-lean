/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.RandomCover
import Mathlib.Tactic

open Finset Real MathlibExt.NumberTheory.GapCover

-- No extra points are charged when the auxiliary set is empty.
example {S P Q : Finset ℕ} {w k y : ℕ} {ε B δ : ℝ} {b : ℕ → ℕ → ℝ}
    (H : JointLaw S k y ε) (hs : BoxShape P Q w k y)
    (hb : WeightedBox P Q (offsets w k) y B (2 * survival S) δ b)
    (hsmall : k ^ 2 * B ≤ ε * (survival S ^ k) ^ 2) :
    ∃ (a : Draw S) (c : Draw P), (∑ q ∈ Q, avoids a {q} * avoids c {q}) ≤
      survival S * Q.card * (δ + exp (-1) + 16 * ε) + 2 * ε * k * P.card := by
  simpa using random_cover H hs hb hsmall (D := 1) le_rfl (by simp) ∅
