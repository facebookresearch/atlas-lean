/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ShortPackets

open MathlibExt.NumberTheory.QuotientPrimeStrip
open Finset Real
open scoped FourierTransform

example {s : Finset ℕ} {X h : ℝ} {i d t : ℕ} (hdt : t < d + i) :
    entry s X h i d t = 0 := by
  simp [entry, hdt.not_ge]

example {s : Finset ℕ} {X h : ℝ} {d : ℕ} (hd : d * d ∈ s) :
    entry s X h 0 d d = (𝐞 (h * X ^ 2 / (d * (d : ℝ))) : ℂ) := by
  simp [entry, hd]

example (X L : ℝ) : Strip X L ∅ :=
  ⟨by simp [Set.ordConnected_def], by simp⟩
