/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.FuzzyViralLoadSIR

/-!
# Tests for the viral-load threshold in the fuzzy SIR model

With `μ = 1/2`, `τ = π = θ = 0`, transmission `β(Ω) = Ω`, recovery `γ = 1/2` and no
disease-induced death, `c = 1` and `K = 1`, the disease-free equilibrium is `(1, 0, 0)` and the
reproduction number at the viral load `Ω` is `Ω` itself:

* at `Ω = 1/2` the disease-free equilibrium is locally exponentially stable;
* at `Ω = 2` it is not Lyapunov stable, and the endemic equilibrium is `(1/2, 1/4, 1/4)`, which is
  locally exponentially stable;
* on the interval `[0, 3]` of viral loads, the threshold viral load is `Ω* = 1`.
-/

namespace DomainsTest.Biology.Epidemiology.FuzzyViralLoadSIR

open Domains.Biology.Epidemiology.FuzzyViralLoadSIR MathlibExt.Analysis.ODE
open scoped NNReal

/-- The parameters of the tests. -/
private noncomputable def P : Params where
  μ := 1 / 2
  τ := 0
  π := 0
  θ := 0
  β := fun Ω => Ω
  γ := fun _ => 1 / 2
  μC := fun _ => 0
  μ_pos := by norm_num
  τ_mem := by norm_num
  π_mem := by norm_num
  θ_mem := by norm_num
  β_nonneg := fun Ω => Ω.2
  γ_nonneg := fun _ => by norm_num
  μC_nonneg := fun _ => le_rfl

-- The reproduction number is the viral load.
private theorem reproductionNumber_P (Ω : ℝ≥0) : P.reproductionNumber Ω = Ω := by
  rw [((Params.viralLoad_threshold P).1 Ω).2.2]
  simp only [P]
  ring

-- The disease-free equilibrium is `(1, 0, 0)`.
example : P.diseaseFree = ![1, 0, 0] := by
  rw [Params.diseaseFree_eq]
  simp only [P]
  norm_num

example : IsLocallyExponentiallyStable (P.field (1 / 2)) P.diseaseFree :=
  ((Params.viralLoad_threshold P).2.1 (1 / 2) (by rw [reproductionNumber_P]; norm_num)).1

example : ¬ IsLyapunovStable (P.field 2) P.diseaseFree :=
  (Params.viralLoad_threshold P).2.2.1 2 (by rw [reproductionNumber_P]; norm_num)

private theorem field_endemic : P.field 2 ![1 / 2, 1 / 4, 1 / 4] = 0 := by
  rw [Params.field_apply]
  simp only [P]
  ext i
  fin_cases i <;> norm_num

example : IsLocallyExponentiallyStable (P.field 2) ![1 / 2, 1 / 4, 1 / 4] :=
  (((Params.viralLoad_threshold P).2.2.2.1 2 (by rw [reproductionNumber_P]; norm_num)).2 _
    field_endemic (by norm_num)).2.2.2.2.2.2.1

example : ∃ Ωs ∈ Set.Icc (0 : ℝ≥0) 3, (Ωs : ℝ) = 1 := by
  have hR : P.reproductionNumber = fun Ω : ℝ≥0 => (Ω : ℝ) := funext reproductionNumber_P
  obtain ⟨Ωs, hs, hcross, -, -⟩ := (Params.viralLoad_threshold P).2.2.2.2 (Set.Icc 0 3)
    Set.ordConnected_Icc (by rw [hR]; exact NNReal.continuous_coe.continuousOn)
    (by rw [hR]; exact fun a _ b _ hab => NNReal.coe_lt_coe.2 hab)
    ⟨0, by simp, 3, by simp, by rw [hR]; norm_num, by rw [hR]; norm_num⟩
  refine ⟨Ωs, hs, ?_⟩
  simp only [P] at hcross
  linarith

end DomainsTest.Biology.Epidemiology.FuzzyViralLoadSIR
