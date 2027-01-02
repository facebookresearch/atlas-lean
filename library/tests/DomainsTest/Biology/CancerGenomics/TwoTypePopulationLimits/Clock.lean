/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TwoTypePopulationLimits.Clock

open Domains.Biology.CancerGenomics TwoTypeBirthDeath TwoTypeBirthDeath.Forest MeasureTheory

-- The count includes the right endpoint, but almost surely no mutation enters at time zero.
example (n : ℕ) {b d ν : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hr : 0 < b - d) (hν : 0 < ν) :
    ∀ᵐ x ∂environmentLaw, ∀ y : ℕ → BirthDeathTumourTree.Noise,
      mutationCount n b d ν 0 (x.1, x.2, y) = 0 := by
  filter_upwards [clock_good n hb hd hr hν] with x hx
  intro y
  by_contra h
  have hroot : 1 ∈ roots (schedule n b d ν x) 0 := by
    rw [hx.counts y 0 le_rfl, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr h⟩
  exact (hx.positive 1 hroot.1).not_ge hroot.2
