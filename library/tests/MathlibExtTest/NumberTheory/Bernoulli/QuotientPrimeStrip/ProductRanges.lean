/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ProductRanges

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset
open scoped FourierTransform

example (s : Finset ℕ) (X h : ℝ) {n : ℕ} (hn : n ∈ s) :
    twist s X h n = (𝐞 (h * X ^ 2 / n) : ℂ) := by
  simp [twist, hn]

example (s : Finset ℕ) (X h : ℝ) (A B : ℕ → ℝ) :
    productSum s X h 1 A B = A 1 * (B 1 * twist s X h 1) := by
  simp [productSum]
