/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.AirFingerPropagation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Checks for the governing equations of steady air-finger propagation

The model predicate unfolds to its governing equations. A model needs a nonempty liquid region
and a tip on the free surface, so an empty liquid region satisfies no instance of the equations.
The bending modulus is positive for positive dimensional constants and `|ν| < 1`, the positive
axial unit vector has length one, and the strip contains every point whose angular coordinate
lies in one closed period. -/

namespace DomainsTest.Biology.Physiology.AirFingerPropagation

open WantedExt.Biology.AirFingerPropagationWanted

variable (R h E μ U σStar ν bubbleStar externalStar Ainf : ℝ)
    (hR : 0 < R) (hh : 0 < h) (hE : 0 < E) (hμ : 0 < μ)
    (hU : 0 < U) (hσ : 0 < σStar) (hν : |ν| < 1)
    (Ω Γ : Set Space) (φ p : Space → ℝ) (u : Space → Space) (v f : Surface)
    (tip : Space) (Dinf : Set Coordinates) (cinf : ℝ → Coordinates) (zinf : ℝ)

-- A model has a nonempty liquid region, a free surface and a tip on it.
example (hm : (governingEquations R h E μ U σStar ν bubbleStar externalStar Ainf hR hh hE hμ hU
      hσ hν Ω Γ φ p u v f tip Dinf cinf zinf).1) :
    IsOpen Ω ∧ Ω.Nonempty ∧ Γ.Nonempty ∧ tip ∈ Γ := by
  obtain ⟨hΩ, hne, hΓ, -, -, -, -, -, -, -, -, -, htip, -⟩ :=
    (governingEquations R h E μ U σStar ν bubbleStar externalStar Ainf hR hh hE hμ hU hσ hν
      Ω Γ φ p u v f tip Dinf cinf zinf).2.1 hm
  exact ⟨hΩ, hne, hΓ, htip⟩

-- An empty liquid region satisfies no instance of the governing equations.
example : ¬ (governingEquations R h E μ U σStar ν bubbleStar externalStar Ainf hR hh hE hμ hU
      hσ hν ∅ Γ φ p u v f tip Dinf cinf zinf).1 := fun hm =>
  Set.not_nonempty_empty ((governingEquations R h E μ U σStar ν bubbleStar externalStar Ainf hR hh
    hE hμ hU hσ hν ∅ Γ φ p u v f tip Dinf cinf zinf).2.1 hm).2.1

-- The bending modulus is positive.
example : 0 < modulus R h E ν := by
  have hν2 : ν ^ 2 < 1 := by
    have := sq_lt_sq' (abs_lt.mp hν).1 (abs_lt.mp hν).2
    simpa using this
  unfold modulus
  have : 0 < 12 * (1 - ν ^ 2) := by linarith
  positivity

-- The positive axial unit vector has length one.
example : length axial = 1 := by
  simp [length, axial, dotProduct, Fin.sum_univ_three]

-- The strip contains every point whose angular coordinate lies in `[0, 2π]`.
example (s : ℝ) : ![s, Real.pi] ∈ strip := by
  change ![s, Real.pi] 1 ∈ Set.Icc 0 (2 * Real.pi)
  have h1 : ![s, Real.pi] 1 = Real.pi := by simp
  rw [h1]
  exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

end DomainsTest.Biology.Physiology.AirFingerPropagation
