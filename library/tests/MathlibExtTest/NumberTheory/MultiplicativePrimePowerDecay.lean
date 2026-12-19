/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MultiplicativePrimePowerDecay
import Mathlib.Tactic

open Filter ArithmeticFunction
open scoped Topology

-- The convolution identity vanishes at every prime power, but not at one.
example : Tendsto (1 : ArithmeticFunction ℂ) atTop (𝓝 0) := by
  apply IsMultiplicative.tendsto_zero_of_prime_powers isMultiplicative_one
  intro ε hε
  refine ⟨2, fun q hq _ ↦ ?_⟩
  rw [one_apply_ne (by omega : q ≠ 1), norm_zero]; exact hε
