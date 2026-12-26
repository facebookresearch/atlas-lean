/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.InvariantPencil
import Mathlib.Tactic.FinCases

/-! # A perturbation of the first diagonal entry -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (u : ℕ → ℝ) (hu : Filter.Tendsto u Filter.atTop (nhds 0)) (hne : ∀ n, u n ≠ 0) :
    ∃ (σ : ℝ), σ ≠ 0 ∧ ∀ b : ℝ, 0 ≤ σ * b →
      ∃ (φ : ℕ → ℕ) (x : ℕ → ℝ), StrictMono φ ∧
        Filter.Tendsto (fun n => pull !![u (φ n),0,1; 0,-1,0; 1,0,0] (shear (x n)))
          Filter.atTop (nhds (pencil b)) := by
  let f : ℝ → M3 := fun a => !![a,0,1; 0,-1,0; 1,0,0]
  have hf : Continuous f := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> fun_prop
  have hs (n : ℕ) : (f (u n)).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  have he (n : ℕ) : f (u n) ≠ pencil (f (u n) 2 2) := fun h =>
    hne n (congrArg (fun a : M3 => a 0 0) h)
  obtain ⟨φ, t, σ, hφ, ht, _, hσ, h⟩ := shear_limits (A := f ∘ u)
    ((hf.tendsto 0).comp hu) hs (by intro n; simp [f, Matrix.det_fin_three]) he
  refine ⟨σ, hσ, fun b hb => ?_⟩
  obtain ⟨s, hlim⟩ := h b hb
  refine ⟨φ, fun n => s * t n, hφ, hlim _ ?_⟩
  exact tendsto_const_nhds.congr fun n => (mul_div_cancel_right₀ _ (ht n).ne').symm

end MathlibExt.Dynamics.IndefiniteValues
