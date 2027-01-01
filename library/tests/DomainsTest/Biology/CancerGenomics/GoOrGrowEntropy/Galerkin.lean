/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Galerkin

/-!
# Checks on the entropy and coefficient penalty

The tangent inequality includes both endpoints of the interval, even though only interior
values occur as new states. Two identical trial fields force their coefficients to be equal
in the penalized system.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis.EntropyModel

example (q : ℝ) : cutoffEntropy 1 (cutoffDensity 1 q) ≤
    min (cutoffDensity 1 q * q) ((cutoffDensity 1 q - 1) * q) := by
  apply le_min
  · simpa [cutoffEntropy] using
      cutoffEntropy_increment one_pos (left_mem_Icc.mpr zero_le_one) q
  · simpa [cutoffEntropy] using
      cutoffEntropy_increment one_pos (right_mem_Icc.mpr zero_le_one) q

example {n : ℕ} (M : EntropyModel n) : ∃ C > 0, ∀ {K h ε : ℝ} (o : M.State K)
    (hh : M.Admissible h), h * C ≤ 1 → 0 < ε →
    ∀ (φ : Fin 2 → E n → ℝ) (hφ : ∀ j, ContDiffOn ℝ 1 (φ j) (closure M.Ω)),
    φ 0 = φ 1 → ∃ a : E 2, a 0 = a 1 ∧
      (∀ j, (∫ x in M.Ω, o.residual (o.advance hh (trial φ a) (trial_smooth M hφ a))
        h (trial φ a) (φ j) x) + h * ε * a j = 0) := by
  obtain ⟨_, _, C, hC, h⟩ := M.exists_step
  refine ⟨C, hC, ?_⟩
  intro K t ε o hh ht hε φ hφ he
  obtain ⟨a, ha, _⟩ := h o hh ht hε hφ
  refine ⟨a, ?_, ha⟩
  have h₀ := ha 0
  rw [he] at h₀
  exact mul_left_cancel₀ (mul_pos hh.pos hε).ne' (add_left_cancel (h₀.trans (ha 1).symm))
