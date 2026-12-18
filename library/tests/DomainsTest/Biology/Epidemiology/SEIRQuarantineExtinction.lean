/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PlanarStability
import Domains.Biology.Epidemiology.SEIRQuarantineExtinction

/-!
# Tests for SEIR extinction below the reproduction threshold

Concrete instance `N = 1000`, `λ₁ = 1/10`, `λ₂ = 1/5`, `λ₃ = 1/10`, `α₁ = 1/2`, `α₂ = 1/3`,
`β₁ = 1/4`, `β₂ = 1/5` (so `R₀ = 29/75 < 1` with all rates positive and quarantine active):

* both extinction conclusions `E(t) → 0` and `I(t) → 0` for an arbitrary global solution
  with nonnegative initial compartments and total population `N`, with `R₀ < 1` checked
  through the Hurwitz criterion;
* the corollary that total infections `E(t) + I(t) → 0`;
* the value of the exposed-component field at a concrete state.
-/

open Filter Topology

namespace DomainsTest.Biology.SEIRQuarantineExtinction

/-- Below threshold on the concrete instance: `R₀ < 1` via the Routh–Hurwitz criterion. -/
private theorem concrete_R0_lt_one : MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
    (!![1 / 10, 1 / 5; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)
    !![1 / 2 + 1 / 3, 0; -(1 / 2), 1 / 4 + 1 / 5] < 1 := by
  have hF : ∀ i j, 0 ≤ (!![1 / 10, 1 / 5; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hV : Matrix.IsNonsingularMMatrix
      (!![1 / 2 + 1 / 3, 0; -(1 / 2), 1 / 4 + 1 / 5] : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
      · norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact absurd rfl hij
    · rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
      constructor
      · rw [Matrix.trace_fin_two]
        norm_num [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [Matrix.det_fin_two]
        norm_num [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hHur : ((!![1 / 10, 1 / 5; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) -
      !![1 / 2 + 1 / 3, 0; -(1 / 2), 1 / 4 + 1 / 5]).IsHurwitz := by
    rw [MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos]
    constructor
    · rw [Matrix.trace_fin_two]
      norm_num [Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [Matrix.det_fin_two]
      norm_num [Matrix.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_sub_iff_R0_lt_one hF
    hV).1 hHur

/-- Both extinction conclusions on the concrete instance with quarantine active. -/
example (x : ℝ → Fin 7 → ℝ)
    (hsolution : IsIntegralCurveOn x
      (fun _ => WantedExt.Biology.SEIRQuarantineExtinctionWanted.field 1000 (1 / 10) (1 / 5)
        (1 / 10) (1 / 2) (1 / 3) (1 / 4) (1 / 5)) (Set.Ici 0))
    (hinitial : ∀ j, 0 ≤ x 0 j) (hpopulation : ∑ j, x 0 j = 1000) :
    Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0) := by
  have hR0 := concrete_R0_lt_one
  exact WantedExt.Biology.SEIRQuarantineExtinctionWanted.tendsto_zero_of_R0_lt_one 1000
    (1 / 10) (1 / 5) (1 / 10) (1 / 2) (1 / 3) (1 / 4) (1 / 5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) x
    hsolution hinitial hpopulation hR0

/-- Corollary: total infections `E(t) + I(t)` tend to zero. -/
example (x : ℝ → Fin 7 → ℝ)
    (h : Tendsto (fun t => x t 1) atTop (𝓝 0) ∧ Tendsto (fun t => x t 2) atTop (𝓝 0)) :
    Tendsto (fun t => x t 1 + x t 2) atTop (𝓝 0) := by
  simpa using h.1.add h.2

/-- The exposed-component field at `S = 900`, `E = 50`, `I = 30` is `-953/30`. -/
example : WantedExt.Biology.SEIRQuarantineExtinctionWanted.field 1000 (1 / 10) (1 / 5)
    (1 / 10) (1 / 2) (1 / 3) (1 / 4) (1 / 5) ![900, 50, 30, 0, 10, 5, 5] 1 = -953 / 30 := by
  norm_num [WantedExt.Biology.SEIRQuarantineExtinctionWanted.field, Matrix.cons_val_zero,
    Matrix.cons_val_one]

end DomainsTest.Biology.SEIRQuarantineExtinction
