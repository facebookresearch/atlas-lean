/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeWindowDriftNoiseSpectrum
import Mathlib.Tactic

open Finset InformationTheory

-- With readout variance four, unit increment variance and zero slope, widening from
-- two to three improves the reading, but widening from four to five makes it worse.
example : let E := fun k : ℕ => (4 : ℝ)/k+((k : ℝ)^2+2*∑ i∈range k,(i : ℝ)^2)/(2*k^2)
    E 3≤E 2 ∧ E 4<E 5 := by
  intro E
  have small := three_window_drift_noise_spectrum 4 1 0 2 (by decide)
  have large := three_window_drift_noise_spectrum 4 1 0 4 (by decide)
  constructor
  · simpa [E] using small.mpr (by norm_num)
  · apply lt_of_not_ge; intro h
    have wrong := large.mp (by simpa [E] using h)
    norm_num at wrong
