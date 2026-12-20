/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.Thermodynamics.RegularSolutionSpinodal

/-!
# Tests for the spinodal of the regular solution

With $k_B = T = 1$:

* at $\Omega = 4 = 4k_BT$ the spinodal compositions are $\frac12(1 \pm 1/\sqrt2)$, half filling
  lies inside the spinodal, and $x = \frac1{10}$, where $x(1-x) < k_BT/(2\Omega)$, has positive
  curvature;
* at $\Omega = 1 \le 2k_BT$ no composition has negative curvature.
-/

public section

open Set Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

namespace DomainsTest.Chemistry.Thermodynamics.RegularSolutionSpinodal

/-- With $k_B = T = 1$ and $\Omega = 4$, the square root $\sqrt{1 - 2k_BT/\Omega}$ in the spinodal
compositions is $1/\sqrt2$. -/
theorem sqrt_four : Real.sqrt (1 - 2 * 1 * 1 / 4) = 1 / Real.sqrt 2 := by
  rw [show (1 : ℝ) - 2 * 1 * 1 / 4 = 2⁻¹ by norm_num, Real.sqrt_inv, one_div]

/-- With $k_B = T = 1$ and $\Omega = 4$, the curvature vanishes at $\frac12(1 \pm 1/\sqrt2)$, and
the region of negative curvature is the open interval between them. -/
theorem spinodal_four :
    deriv (deriv (freeEnergy 4 1 1)) ((1 - 1 / Real.sqrt 2) / 2) = 0 ∧
    deriv (deriv (freeEnergy 4 1 1)) ((1 + 1 / Real.sqrt 2) / 2) = 0 ∧
    {x ∈ Ioo (0 : ℝ) 1 | deriv (deriv (freeEnergy 4 1 1)) x < 0} =
      Ioo ((1 - 1 / Real.sqrt 2) / 2) ((1 + 1 / Real.sqrt 2) / 2) := by
  have h := regularSolution_spinodal (Ω := 4) (k_B := 1) (T := 1) (by norm_num) one_pos one_pos
  dsimp only at h
  obtain ⟨-, -, -, -, hsup⟩ := h
  obtain ⟨-, -, -, hset, hm, hp, -⟩ := hsup (by norm_num)
  rw [sqrt_four] at hset hm hp
  exact ⟨hm, hp, hset⟩

/-- With $k_B = T = 1$ and $\Omega = 4$, half filling has negative curvature. -/
theorem half_mem_spinodal : deriv (deriv (freeEnergy 4 1 1)) (1 / 2) < 0 := by
  have h := regularSolution_spinodal (Ω := 4) (k_B := 1) (T := 1) (by norm_num) one_pos one_pos
  dsimp only at h
  exact (h.1 (1 / 2) ⟨by norm_num, by norm_num⟩).2 (by norm_num)

/-- With $k_B = T = 1$ and $\Omega = 4$, the composition $x = \frac1{10}$ has positive curvature. -/
theorem curvature_pos_tenth : 0 < deriv (deriv (freeEnergy 4 1 1)) (1 / 10) := by
  have h := regularSolution_spinodal (Ω := 4) (k_B := 1) (T := 1) (by norm_num) one_pos one_pos
  dsimp only at h
  exact h.2.1 (1 / 10) ⟨by norm_num, by norm_num⟩ (by norm_num)

/-- With $k_B = T = 1$ and $\Omega = 1$, no composition has negative curvature. -/
theorem spinodal_empty_one :
    {x ∈ Ioo (0 : ℝ) 1 | deriv (deriv (freeEnergy 1 1 1)) x < 0} = ∅ := by
  have h := regularSolution_spinodal (Ω := 1) (k_B := 1) (T := 1) one_pos one_pos one_pos
  dsimp only at h
  exact h.2.2.1 (by norm_num)

end DomainsTest.Chemistry.Thermodynamics.RegularSolutionSpinodal
