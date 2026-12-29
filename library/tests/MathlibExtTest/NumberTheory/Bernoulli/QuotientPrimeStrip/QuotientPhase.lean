/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.QuotientPhase

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset Real
open scoped FourierTransform

example {R X : ℝ} (hr : 1 ≤ R) (hx : R ^ 34 ≤ X) (h : 0 < R * √X) :
    R ^ 16 ≤ X / (R * √X) :=
  complementary_scale hr hx h le_rfl

example {s : Finset ℕ} (hs : Set.OrdConnected (s : Set ℕ))
    {X R : ℝ} (hr : 42 ≤ R) (hx : R ^ 34 ≤ X)
    {d : ℕ} (hd : 1 ≤ (d : ℝ)) (hD : (d : ℝ) ≤ R * √X)
    (ht : ∀ t ∈ s, X < (d : ℝ) * t ∧ (d : ℝ) * t ≤ X * R ^ 2) :
    ‖∑ t ∈ s, (𝐞 (X ^ 2 / (d * (t : ℝ))) : ℂ) *
        star (𝐞 (X ^ 2 / ((d + 1 : ℕ) * (t : ℝ))) : ℂ)‖ ≤ X / d / R := by
  simpa only [one_mul] using packet_correlation hs hr hx (zero_lt_one.trans_le hd) hD
    le_rfl (by linarith) (d := d) (e := d + 1) le_rfl (by push_cast; linarith)
    (Nat.lt_succ_self d) (by push_cast; linarith) ht
