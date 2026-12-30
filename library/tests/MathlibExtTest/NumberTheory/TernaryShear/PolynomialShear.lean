/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.PolynomialShear
import Mathlib.Tactic.FinCases

/-! # Constant and quartic cases of the ternary shear -/

open MathlibExt.NumberTheory.TernaryShear Matrix Filter Topology

example (c f : ℝ) (hd : (J + sym 0 0 c (-c) 0 f).det = J.det) :
    sym 0 0 c (-c) 0 f = E f := by
  refine eq_E_of_coefficients_eq_zero ?_ hd ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i
    fin_cases i <;> simp [coefficients, sym]

example (a t : ℝ) :
    ((U (-t))ᵀ * sym a 0 0 0 0 0 * U (-t)) 2 2 = a / 4 * t ^ 4 := by
  have hs : (sym a 0 0 0 0 0).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [shear_entry hs]
  simp [eval_drift, coefficients, sym]

example (D : ℕ → Mat) (h : Tendsto D atTop (𝓝 0)) (hs : ∀ i, (D i).IsSymm)
    (hd : ∀ i, (J + D i).det = J.det) (hn : ∀ i, D i ≠ E (D i 2 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      ∃ a, Tendsto (fun i => (U (-t i))ᵀ * D (φ i) * U (-t i)) atTop (𝓝 (E a)) := by
  obtain ⟨φ, hφ, l, hl, hz, p, _, _, hp⟩ := extract h hs hd hn
  refine ⟨φ, hφ, fun i => (l i)⁻¹, ?_, p.eval 1, hp 1 _ ?_⟩
  · exact (tendsto_nhdsWithin_iff.mpr ⟨hz, Eventually.of_forall hl⟩).inv_tendsto_nhdsGT_zero
  · simpa only [mul_inv_cancel₀ (hl _).ne'] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ)))
