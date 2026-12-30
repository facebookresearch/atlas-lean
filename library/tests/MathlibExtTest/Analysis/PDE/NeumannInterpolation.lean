/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.NeumannInterpolation

/-!
# Interpolation on the unit ball

At a fixed small scale, bound the squared L² norm of Neumann data by
a constant times the sum of the squared mass and the gradient energy.
-/

open MeasureTheory Metric Set
open MathlibExt.Analysis.PDE.NeumannCylinder
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

local notation "Ω" => ball (0 : E 3) 1

example : ∃ C : ℝ, 0 < C ∧ ∀ u : E 3 → ℝ, MemNeumannH2 Ω u →
    ∃ G : Fin 3 → E 3 → ℝ, (∀ i, IsWeakPartialDerivOn Ω i u (G i)) ∧
    (∫ x in Ω, u x ^ 2) ≤ C * ((∑ i, ∫ x in Ω, G i x ^ 2) + (∫ x in Ω, |u x|) ^ 2) := by
  obtain ⟨C, r, hC, hr, h⟩ :=
    (show IsSmoothBoundedDomain Ω from isSmoothBoundedDomain_ball).exists_interpolation_bound
  refine ⟨C * (r ^ 2 + 1 / r ^ 3), by positivity, ?_⟩
  rintro u ⟨hu, G, _, hg, _⟩
  refine ⟨G, fun i => (hg i).2, (h r ⟨hr, le_rfl⟩ u G hu hg).trans ?_⟩
  have hd : 0 ≤ ∑ i, ∫ x in Ω, G i x ^ 2 :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [div_eq_inv_mul, one_div]
  nlinarith only [mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le 3)) hd,
    mul_nonneg (sq_nonneg r) (sq_nonneg (∫ x in Ω, |u x|))]
