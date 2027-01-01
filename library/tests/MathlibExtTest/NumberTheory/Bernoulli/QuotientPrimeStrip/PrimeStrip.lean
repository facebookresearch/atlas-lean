/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.PrimeStrip

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset
open scoped FourierTransform

example {X L : ℝ} {R : ℕ} {s : Finset ℕ} (a : Scale X L R) (hs : Strip X L s) :
    ‖∑ p ∈ s.filter Nat.Prime, (𝐞 (R * X ^ 2 / (p : ℝ)) : ℂ)‖ ≤ 4 * X / L ^ 80 :=
  a.primes hs (by linarith [a.low, a.le_width]) le_rfl

example {X L : ℝ} {R : ℕ} (a : Scale X L R) (h : ℝ) (h₁ : 1 ≤ h) (h₂ : h ≤ R) :
    (0 : ℝ) ≤ 4 * X / L ^ 80 := by
  have hs : Strip X L ∅ := ⟨by simp [Set.ordConnected_def], by simp⟩
  simpa using a.primes hs h₁ h₂
