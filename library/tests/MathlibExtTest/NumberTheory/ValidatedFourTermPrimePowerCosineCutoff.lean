/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ValidatedFourTermPrimePowerCosineCutoff

import Mathlib

open Real

example : ∃ v : ℝ, (-2190750 / 1000000 : ℝ) < v ∧ v < -2190749 / 1000000 := by
  have h := MetaMathlibExt.validated_four_term_prime_power_cosine_cutoff.2.2.2.2 (0 : Fin 3)
  dsimp only at h
  exact ⟨_, by convert h.1 using 1; norm_num, by convert h.2 using 1; norm_num⟩
