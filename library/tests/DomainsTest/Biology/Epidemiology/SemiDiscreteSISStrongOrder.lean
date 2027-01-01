/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder
import Mathlib.Tactic.NormNum

/-! # Tests for the strong order of the semi-discrete scheme for the stochastic SIS model -/

namespace DomainsTest.Biology.Epidemiology.SemiDiscreteSISStrongOrder

open WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted
open MeasureTheory ProbabilityTheory
open scoped NNReal

-- The transformation `x / (K - x)` sends `K / 4` to `1 / 3`.
example : transZ 4 (fun _ (_ : Unit) ↦ 1) 0 () = 1 / 3 := by
  norm_num [transZ]

-- For `K = β = γ = σ = 1` and `b = 0`: `φ(1) = 0 - 1 + 1 / 2`, so `F̂(1) = -1 / 2`.
example : sisFhat 1 1 0 1 1 1 = -1 / 2 := by
  norm_num [sisFhat, sisPhi, sisEta]

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
  (hBcont : ∀ ω, Continuous fun t ↦ B t ω) (hBF : Adapted F B)
  (hBindep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)

include hB hBcont hBF hBindep

-- Negative moments: `E ẑ_t⁻¹` is bounded on `[0, 1]`, for the parameters
-- `K = 2`, `β = 3`, `b = 0`, `γ = 1`, `σ = 1` and `I₀ = 1`.
example (I : ℝ≥0 → Ω → ℝ) (hI : IsSISSolution P F B 2 3 0 1 1 1 I) :
    ∃ M : ℝ, ∀ t : ℝ≥0, (t : ℝ) ≤ 1 →
      Integrable (fun ω ↦ transZ 2 I t ω ^ (-1 : ℝ)) P ∧
        ∫ ω, transZ 2 I t ω ^ (-1 : ℝ) ∂P ≤ M :=
  ((strongOrder_one hB hBcont hBF hBindep 2 3 0 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ 1 1 one_pos one_pos).1 I hI).2.2.2 (-1)

-- One constant serves every step size and every solution: here for the mean square error.
example : ∃ C : ℝ, ∀ Δ : ℝ≥0, 0 < Δ → Δ < 1 → ∀ I, IsSISSolution P F B 2 3 0 1 1 1 I →
    ∫ ω, (Finset.range (⌈1 / (Δ : ℝ)⌉₊ + 1)).sup' Finset.nonempty_range_add_one (fun n ↦
      |schemeY 2 (schemeX B 2 3 0 1 1 1 Δ) n ω - I (gridPt Δ n) ω| ^ (2 : ℝ)) ∂P ≤
        C * (Δ : ℝ) ^ (2 : ℝ) :=
  (strongOrder_one hB hBcont hBF hBindep 2 3 0 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ 2 1 two_pos one_pos).2

end

end DomainsTest.Biology.Epidemiology.SemiDiscreteSISStrongOrder
