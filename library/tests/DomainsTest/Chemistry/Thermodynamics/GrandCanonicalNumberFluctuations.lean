/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Checks for grand-canonical particle-number fluctuations

Apply the theorem to the classical ideal gas with unit `k, T, V` and one-particle partition
function `1`, on all chemical potentials, and read off at `μ = 0` that the particle number has
the Poisson law with rate `1` and variance equal to its mean.
-/

@[expose] public section

namespace Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations

open MeasureTheory ProbabilityTheory

-- The ideal-gas weights `exp (μ N) / N!` are summable at every chemical potential.
private theorem idealGas_summable (μ : ℝ) :
    Summable fun N : ℕ => Real.exp (1 / (1 * 1) * μ * N) * (1 ^ N / (N.factorial : ℝ)) := by
  convert Real.summable_pow_div_factorial (Real.exp μ) using 1
  ext N
  rw [← Real.exp_nat_mul, one_pow, mul_one_div]
  congr 2
  ring

-- At `μ = 0`, the unit ideal gas has the Poisson law with rate `1`, and its variance is its mean.
private theorem idealGas_unit_law :
    let Q : ℕ → ℝ := fun N => 1 ^ N / (N.factorial : ℝ)
    let weight (N : ℕ) : ℝ := Real.exp (1 / (1 * 1) * 0 * N) * Q N
    let law : Measure ℕ :=
      Measure.sum fun N : ℕ => ENNReal.ofReal (weight N / ∑' M : ℕ, weight M) • Measure.dirac N
    law = poissonMeasure 1 ∧ variance (fun N : ℕ => (N : ℝ)) law = ∫ N, (N : ℝ) ∂law := by
  intro Q weight law
  have h := (WantedExt.Chemistry.particleNumberFluctuations 1 1 1 one_pos one_pos one_pos Q
    (by simp [Q]) (fun N _ => by positivity) ⟨1, one_pos, by simp [Q]⟩ Set.univ isOpen_univ
    Set.ordConnected_univ Set.univ_nonempty (fun μ _ => idealGas_summable μ)).2 0 trivial
  obtain ⟨hlaw, hvar, -⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 one_pos fun N => rfl
  refine ⟨?_, hvar⟩
  convert hlaw using 2
  simp

end Domains.Chemistry.Thermodynamics.GrandCanonicalNumberFluctuations
