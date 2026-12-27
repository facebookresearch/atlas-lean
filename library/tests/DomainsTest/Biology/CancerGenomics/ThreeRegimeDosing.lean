/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ThreeRegimeDosing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Tests for pointwise dosing with Michaelis–Menten pharmacodynamics -/

open Domains.Biology.CancerGenomics.ThreeRegimeDosing

-- A dose of `1` with weight `2` and potential `-2` costs `2 - 1 = 1`.
example : channelObjective 2 (-2) 1 = 1 := by
  norm_num [channelObjective]

-- No dose when the potential is at least `-a`.
example : Real.saturatingArgmin 1 0 3 = 0 := by
  norm_num [Real.saturatingArgmin]

-- The maximal dose when the potential is at most `-a (1 + m)²`.
example : Real.saturatingArgmin 1 (-20) 3 = 3 := by
  norm_num [Real.saturatingArgmin]

-- In between, the interior dose `-1 + √(-φ / a)`: here `-1 + √4 = 1`.
example : Real.saturatingArgmin 1 (-4) 3 = 1 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  norm_num [Real.saturatingArgmin, h]

-- The Hamiltonian adds the two channel objectives to the dose-free part.
example : hamiltonian 5 2 1 (-2) 0 (1, 0) = 6 := by
  norm_num [hamiltonian, channelObjective]

open WantedExt.Biology.ThreeRegimeDosingWanted

-- The first channel is interior; the second is exactly at its upper-dose threshold.
example (C : ℝ) : IsMinOn (hamiltonian C 1 2 (-4) (-18))
    (Set.Icc 0 3 ×ˢ Set.Icc 0 2) (1, 2) := by
  have h := (three_regime_pointwise_minimizers C 1 2 3 1 1 3 1 2 4 (-3) 2 3 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
  norm_num [Real.saturatingArgmin] at h ⊢
  exact h

-- Even on a singleton dose interval, the curvature is the ordinary second derivative.
example : HasDerivAt (deriv (channelObjective 1 (-1))) 2 0 := by
  have h := (three_regime_pointwise_minimizers 0 1 1 1 0 0 0 1 0 1 0 0 0 0
    (by norm_num) (by norm_num) le_rfl le_rfl).1
  obtain ⟨_, _, _, _, _, hderiv⟩ := h
  simpa using (hderiv 0 ⟨le_rfl, le_rfl⟩).2
