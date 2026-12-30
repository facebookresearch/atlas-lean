/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.TheoryOfComputation.BuchiComplementLowerBound

/-! # Tests for Yan's Büchi complementation lower bound -/

namespace MathlibExtTest.TheoryOfComputation.BuchiComplementLowerBound

open Cslib.Automata.NA Cslib.Automata.ωAcceptor Filter
open Cslib.BuchiComplementLowerBoundWanted

-- Every fixed complement size is insufficient for all sufficiently large witness sizes.
example (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∃ a : Buchi (Fin n) (Fin 7),
    ∀ b : Buchi (Fin k) (Fin 7), language b ≠ (language a)ᶜ := by
  obtain ⟨L, hΘ, hw⟩ := yan_buchi_complement_lower_bound_wanted
  obtain ⟨c, hc, hh⟩ := hΘ.isBigO_symm.exists_pos
  have hab : ∀ᶠ n : ℕ in atTop, c * k + 2 ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hh.bound, hab, eventually_ge_atTop (3 : ℕ)] with n h hnc hn
  obtain ⟨a, ha⟩ := hw n (by omega)
  refine ⟨a, fun b hb => ?_⟩
  have hm : (L n : ℝ) ≤ k := by exact_mod_cast ha k b hb
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (n : ℝ) ≤ (0.76 * (n : ℝ)) ^ n := by
    have hp : (0.76 * (n : ℝ)) ^ 2 ≤ (0.76 * (n : ℝ)) ^ n :=
      pow_le_pow_right₀ (by linarith) (by omega)
    nlinarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_left hm hc.le]

end MathlibExtTest.TheoryOfComputation.BuchiComplementLowerBound
