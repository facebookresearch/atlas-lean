/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ScalarCauchyData
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FinCases

/-! # Tests for scalar Cauchy data on a coordinate hyperplane -/

namespace MathlibExtTest.Analysis.ScalarCauchyData

open Filter
open scoped Topology
open MathlibExt.Analysis.CauchyKovalevskayaWanted.Analysis (E)
open WantedExt.Analysis.ScalarCauchyDataWanted

variable {d : ℕ} (x₀ : E d)

-- An empty family is not Cauchy data, even though the derivative equations are vacuous.
example (u : ℝ × E d → ℝ) (g : Fin 0 → E d → ℝ) :
    ¬(IsScalarCauchyData d 0 u x₀ g).val := by
  intro h
  exact Nat.not_succ_le_zero 0 h.1

-- Order one prescribes the trace throughout a neighbourhood, not just at its centre.
example (u : ℝ × E d → ℝ) (g : Fin 1 → E d → ℝ) (h : (IsScalarCauchyData d 1 u x₀ g).val) :
    ∀ᶠ x in 𝓝 x₀, u (0, x) = g 0 x := by
  filter_upwards [h.2.2] with x hx
  simpa using hx.2 0

-- For u(t, x) = t the value is zero and the first transverse derivative is one.
example : (IsScalarCauchyData d 2 Prod.fst x₀ (fun j _ => (j.val : ℝ))).val := by
  refine (IsScalarCauchyData d 2 Prod.fst x₀ _).property.mpr ?_
  refine ⟨by decide, fun _ => analyticAt_const, Eventually.of_forall fun _ => contDiffAt_id,
    Eventually.of_forall fun _ j => ?_⟩
  fin_cases j <;> simp [deriv_id'']

end MathlibExtTest.Analysis.ScalarCauchyData
