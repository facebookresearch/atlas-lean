/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.KnottZoeppritz
import Mathlib.Tactic.NormNum

/-! # Boundary cases for Knott–Zoeppritz reflection and transmission -/

open WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted

-- A grazing mode has zero vertical slowness and is not counted in the flux.
example : vslow 2 (1 / 2) = 0 ∧ propagates 2 (1 / 2) = 0 := by
  norm_num [vslow, propagates]

-- The evanescent branch has positive imaginary part, not a negative real square root.
example : vslow 1 2 = Complex.I * (Real.sqrt 3 : ℂ) ∧ propagates 1 2 = 0 := by
  norm_num [vslow, propagates]

-- Equal media: pure transmission really satisfies both the displacement and traction tests.
example (α β ρ ω p : ℝ) (hb : 0 < β) (ha : β < α) (hr : 0 < ρ) :
    WeldedContact ⟨α, β, ρ, α, β, ρ, hb, ha, hr, hb, ha, hr⟩ ω p ![0, 0, 1, 0] := by
  intro x t
  simp [interfaceTraction, upperField, lowerField]
