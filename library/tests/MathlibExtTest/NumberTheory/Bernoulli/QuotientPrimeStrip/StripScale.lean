/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.StripScale

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset Real Filter

example : ∀ᶠ X : ℝ in atTop, ⌊X⌋₊ < ⌊X * (log X ^ 2) ^ 2⌋₊ :=
  eventually_scale.mono fun _ a => a.floor_lt

example {X L : ℝ} {R : ℕ} (a : Scale X L R) :
    (∑ p ∈ window X L, weight X p) ≤ X + 2 * X / L ^ 2 :=
  sub_le_iff_le_add'.mp (abs_le.mp a.total).2
