/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.CondensedMatter.Viscoelasticity.OscillatoryMaxwell
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of the Maxwell response in oscillatory shear -/

open Viscoelasticity OscillatoryMaxwell PhyslibExt.Circuits.RMSAveragePower
open Complex (I)
open Set Filter Topology

namespace OscillatoryMaxwellTest

/-- A branch with relaxation time two. -/
private def branch : MaxwellBranch := ⟨2, 4, by norm_num, by norm_num⟩

/-- The nonpositive frequencies are deliberately assigned an unrelated value. -/
private noncomputable def G (ω : ℝ) : ℂ :=
  if 0 < ω then 4 * I * ω / (1 + I * ω * 2) else 7

-- The normalization is peak, not RMS, with a positive imaginary phase in the exponential.
example (a ω t : ℝ) (z : ℂ) :
    peakWaveform (a * z) ω t = a * (z * Complex.exp (I * ω * t)).re ∧
    peakWaveform a ω t = a * (Complex.exp (I * ω * t)).re := by
  have he : ((ω * t : ℝ) : ℂ) * I = I * ω * t := by
    rw [Complex.ofReal_mul]
    ring
  simp only [peakWaveform, he, mul_assoc, Complex.re_ofReal_mul, and_self]

-- The harmonic law holds at every time for every positive frequency.
private lemma histories (ω : ℝ) (hω : 0 < ω) :
    ∃ ds de, branch.IsHistory univ (peakWaveform (3 * G ω) ω) ds (peakWaveform 3 ω) de := by
  have hd : (1 : ℂ) + I * ω * 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [Complex.mul_re, Complex.mul_im] at this
  have hτ : branch.relaxationTime = 2 := by norm_num [branch, MaxwellBranch.relaxationTime]
  have law := history_iff branch (a := 3) (by norm_num) hω (G ω)
  simp only [Complex.ofReal_ofNat, hτ] at law
  apply law.mpr
  rw [G, ite_eq_left hω, div_mul_cancel₀ _ hd]
  norm_num [branch]

-- At the crossover both moduli are one. The limits ignore the assigned value at zero.
example : G 0 = 7 ∧ ((G (1 / 2)).re = 1 ∧ (G (1 / 2)).im = 1) ∧
    Tendsto (fun ω : ℝ ↦ G ω / (I * ω)) (𝓝[>] 0) (𝓝 4) ∧ Tendsto G atTop (𝓝 2) := by
  obtain ⟨_, coeff, low, high⟩ := response branch 3 (by norm_num) G (by simpa using histories)
  refine ⟨by simp [G], ?_, ?_, ?_⟩
  · have h := coeff (1 / 2) (by norm_num)
    norm_num [branch, MaxwellBranch.relaxationTime] at h
    exact h
  · simpa [branch] using low
  · simpa [branch] using high

end OscillatoryMaxwellTest
