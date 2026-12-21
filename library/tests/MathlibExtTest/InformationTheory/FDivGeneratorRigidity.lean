/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FDivGeneratorRigidity

open InformationTheory

-- A quadratic generator cannot vanish on every normalized binary pair.
example : ¬ ∀ p ∈ Set.Icc (0:ℝ) 1, ∀ q ∈ Set.Ioo (0:ℝ) 1,
    q*(p/q-1)^2 + (1-q)*((1-p)/(1-q)-1)^2 = 0 := by
  intro h
  have hh := (fDiv_generator_rigidity (A := Bool) (fun t => (t-1)^2) (fun _ => 0)).1
  obtain ⟨c,hc⟩ := hh.mp (by simpa using h)
  have h₀ := hc 0 (by norm_num); have h₂ := hc 2 (by norm_num)
  norm_num at h₀ h₂; linarith
