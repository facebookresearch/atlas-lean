/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BinomialBandLeastCoverage
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory Set

example (l h : ℝ) (hl : l ∈ Icc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1) (lh : l ≤ h) :
    let B := fun p => binomTail 2 1 p - binomTail 2 2 p
    ∀ x ∈ Icc l h, min (B l) (B h) ≤ B x := by
  intro B x hx
  exact ((binomial_band_least_coverage 0 1 0 (by decide)).2.2.2 l h hl hh lh).2 ⟨x,hx,rfl⟩
