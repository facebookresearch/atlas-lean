/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.PolynomialAverages.LpConvergence

import Mathlib.Tactic

/-! Uses of the general form of the norm convergence of bilinear polynomial averages. -/

@[expose] public section

namespace MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.LpConvergence

open MeasureTheory Filter Topology
open scoped ENNReal
open MathlibExt.Dynamics.PolynomialAverages

universe u

-- Averages along the squares and the cubes, for conjugate exponents.
example {α : Type u} [MeasurableSpace α] {μ : Measure α} {T : α ≃ᵐ α}
    (hT : MeasurePreserving T μ μ) {q₁ q₂ : ℝ≥0∞} [ENNReal.HolderConjugate q₁ q₂] (hq₁ : q₁ ≠ ∞)
    (hq₂ : q₂ ≠ ∞) {f g : α → ℂ} (hf : MemLp f q₁ μ) (hg : MemLp g q₂ μ) :
    ∃ h : α → ℂ, MemLp h 1 μ ∧ Tendsto (fun K => eLpNorm (complexAvg T (fun n => (n : ℤ) ^ 2)
      (fun n => (n : ℤ) ^ 3) f g K - h) 1 μ) atTop (𝓝 0) := by
  refine exists_tendsto_eLpNorm_complexAvg_sub hT (e := 3) ?_ ?_ ?_ le_rfl hq₁ hq₂ hf hg
  · intro h k l n
    simp only [fwdDiff]
    push_cast
    ring
  · intro h k l n
    simp only [fwdDiff]
    push_cast
    ring
  · intro h
    have := h 2
    norm_num at this

-- The averages of constant functions are constant.
example {α : Type u} [MeasurableSpace α] (T : α ≃ᵐ α) (p₁ p₂ : ℕ → ℤ) (a b : ℂ) (K : ℕ)
    (hK : K ≠ 0) (x : α) : complexAvg T p₁ p₂ (fun _ => a) (fun _ => b) K x = a * b := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  simp [complexAvg, hK']

end MathlibExtTest.Dynamics.Ergodic.PolynomialAverages.LpConvergence
