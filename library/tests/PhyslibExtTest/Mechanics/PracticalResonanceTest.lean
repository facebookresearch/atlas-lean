/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Mechanics.PracticalResonance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Practical resonance checks

Concrete consumers of `PhyslibExt.Mechanics.PracticalResonance`: the steady amplitude bounds every
steady displacement and is the static deflection `|F₀| / k` at zero driving frequency; zero is
never a practical resonance frequency; and the oscillator `m = c = k = F₀ = 1` has the practical
resonance frequency `√(1 / 2)`, with practical resonance amplitude `1 / √(3 / 4)`.
-/

namespace PhyslibExtTest.Mechanics.PracticalResonance

open PhyslibExt.Mechanics.OscillatorResponse PhyslibExt.Mechanics.PracticalResonance

-- The positive real number `1`.
private def one : {x : ℝ // 0 < x} := ⟨1, one_pos⟩

-- Every steady displacement is at most the steady amplitude.
example (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ ω t : ℝ) :
    |particularResponse m c k F₀ ω t| ≤ steadyAmplitude m c k F₀ ω := by
  rw [steadyAmplitude_def]
  refine le_ciSup (f := fun s => |particularResponse m c k F₀ ω s|)
    ⟨|steadyStateCos m c k F₀ ω| + |steadyStateSin m c k F₀ ω|, ?_⟩ t
  rintro _ ⟨s, rfl⟩
  simp only [particularResponse]
  calc |steadyStateCos m c k F₀ ω * Real.cos (ω * s) + steadyStateSin m c k F₀ ω * Real.sin (ω * s)|
      ≤ |steadyStateCos m c k F₀ ω| * |Real.cos (ω * s)| +
          |steadyStateSin m c k F₀ ω| * |Real.sin (ω * s)| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ |steadyStateCos m c k F₀ ω| * 1 + |steadyStateSin m c k F₀ ω| * 1 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ = |steadyStateCos m c k F₀ ω| + |steadyStateSin m c k F₀ ω| := by ring

-- At zero driving frequency the steady amplitude is the static deflection `|F₀| / k`.
example (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ : ℝ) :
    steadyAmplitude m c k F₀ 0 = |F₀| / k := by
  rw [steadyAmplitude_eq, steadyStateDenominator,
    show ((k : ℝ) - m * 0 ^ 2) ^ 2 + ((c : ℝ) * 0) ^ 2 = (k : ℝ) ^ 2 by ring,
    Real.sqrt_sq k.2.le]

-- Zero is never a practical resonance frequency.
example (m : ℝ) (c k : {x : ℝ // 0 < x}) (F₀ : ℝ) :
    ¬ IsPracticalResonanceFrequency m c k F₀ 0 :=
  fun h => lt_irrefl 0 (isPracticalResonanceFrequency_iff.mp h).1

-- For `m = c = k = F₀ = 1`, `D(ω) = (ω ^ 2 - 1 / 2) ^ 2 + 3 / 4`, so `√(1 / 2)` is a practical
-- resonance frequency, and the practical resonance amplitude is `1 / √(3 / 4)`.
example : IsPracticalResonanceFrequency 1 one one 1 √(1 / 2) ∧
    practicalResonanceAmplitude 1 one one 1 √(1 / 2) = 1 / √(3 / 4) := by
  have hr : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hDr : steadyStateDenominator 1 one one √(1 / 2) = 3 / 4 := by
    simp only [steadyStateDenominator, one]
    nlinarith [hr]
  have hC : ∀ ω, steadyAmplitude 1 one one 1 ω = 1 / √(steadyStateDenominator 1 one one ω) := by
    intro ω
    rw [steadyAmplitude_eq, abs_one]
  refine ⟨isPracticalResonanceFrequency_iff.mpr
    ⟨Real.sqrt_pos.mpr (by norm_num), fun ω _ => ?_⟩, ?_⟩
  · rw [hC, hC, hDr]
    have hD : 3 / 4 ≤ steadyStateDenominator 1 one one ω := by
      simp only [steadyStateDenominator, one]
      nlinarith [sq_nonneg (ω ^ 2 - 1 / 2)]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_le_sqrt hD)
  · rw [practicalResonanceAmplitude_def, hC, hDr]

end PhyslibExtTest.Mechanics.PracticalResonance
