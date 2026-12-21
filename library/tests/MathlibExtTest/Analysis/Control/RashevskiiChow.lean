/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.RashevskiiChow

/-!
# Controllability of the nonholonomic integrator

Its two control fields span at most a plane at each point of three-dimensional space.
Their bracket supplies the missing direction.
-/

open Set MathlibExt.Analysis.Control
open scoped ContDiff

example (p q : Fin 3 → ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ (u : ℝ → Fin 2 → ℝ) (x : ℝ → Fin 3 → ℝ), Measurable u ∧ ContinuousOn x (Icc 0 T) ∧
      x 0 = p ∧ x T = q ∧ ∀ t ∈ Icc 0 T,
        x t = p + ∫ s in (0 : ℝ)..t, ∑ i, u s i • nonholonomicFields i (x s) := by
  have hf (i : Fin 2) : ContDiffOn ℝ ∞ (nonholonomicFields i) univ := by
    apply ContDiff.contDiffOn
    rw [contDiff_pi]
    intro j
    fin_cases i <;> fin_cases j <;> simp [nonholonomicFields] <;> fun_prop
  obtain ⟨u, hu, -, x, hx, -, h₀, h₁, hd⟩ := NonlinearControlWanted.rashevskii_chow
    nonholonomicFields isOpen_univ isConnected_univ hf
    (fun z _ ↦ accessibilitySpace_nonholonomicFields_eq_top z) (mem_univ p) (mem_univ q) hT
  exact ⟨u, x, hu, hx, h₀, h₁, hd⟩
