/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.CoalescentDistance

/-!
# Boundary cases for coalescent distances
-/

open MathlibExt.Biology.Phylogenetics.CoalescentDistance MeasureTheory Set

example : (conditionalDistance 8 0 0).real {0} = 1 := by
  rw [conditionalDistance_real_singleton, mismatch_eq le_rfl le_rfl]
  norm_num

example : (conditionalDistance 4 1 3).real {5} = 0 := by
  rw [conditionalDistance_real_singleton, Nat.choose_eq_zero_of_lt (by decide)]
  simp

example (τ : ℝ) : ∀ᵐ j ∂locusDistance 0 τ, j = 0 := by
  simpa using ae_le_locusDistance 0 τ

example (x : Fin 0 → ℕ) : lociDistance 0 3 1 {x} = 1 := by
  simp [lociDistance_singleton]

example (k : ℕ) : earlyDistance k 0 univ = 0 := by
  simp [(earlyDistance_mass k le_rfl).1]

example (k : ℕ) : locusDistance k 0 =
    earlyDistance k 1 + ENNReal.ofReal (Real.exp (-1)) • locusDistance k 1 := by
  simpa using locusDistance_mixture k (f := 1) (by simp)
