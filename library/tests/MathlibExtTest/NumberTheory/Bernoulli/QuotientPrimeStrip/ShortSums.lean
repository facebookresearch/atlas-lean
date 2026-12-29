/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ShortSums

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset

example {s : Finset ℕ} {N : ℕ} (hs : ∀ t ∈ s, t ≤ N)
    {f : ℕ → ℂ} (hf : ∀ m : ℕ, ‖∑ t ∈ s.filter (· < m), f t‖ ≤ 0) :
    ∑ t ∈ s, f t = 0 := by
  have h := weighted_sum hs (w := fun _ => 1) (Or.inl monotone_const)
    ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ le_rfl hf
  simpa using h

example {X L h : ℝ} {R N : ℕ} {s : Finset ℕ} (hs : Strip X L s) (hl : 2 ≤ L)
    (hlr : L ≤ R) (hr : 42 ≤ (R : ℝ)) (hx : (R : ℝ) ^ 66 ≤ X)
    (hh : 1 ≤ h) (hh' : h ≤ R) {A : ℕ → ℝ}
    (ha : ∀ d ∈ Icc 1 N, |A d| ≤ L) (hz : ∀ d > R ^ 2, A d = 0) :
    ‖productSum s X h N A (fun _ => 1)‖ ≤ 2 * L ^ 2 * X / R ^ 2 :=
  short_products hs hl hlr hr hx hh hh' ha hz monotone_const zero_le_one (by linarith)
