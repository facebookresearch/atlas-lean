/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.MixedFormDuality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Convex.LPDuality Matrix Set

namespace MathlibExtTest.Analysis.Convex.MixedFormDuality

-- Row 0 bounds x₁ above; row 1 forces the free variable x₀ = −3. Only x₁ is sign-constrained.
-- In the dual only y₀ is sign-constrained; column 0 forces the free multiplier y₁ = −2.
private def A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def b : Fin 2 → ℝ := ![2, -3]
private def c : Fin 2 → ℝ := ![-2, 1]
private abbrev P := mixedPrimal {0} {1} A b
private abbrev D := mixedDual {0} {1} A c

private theorem primal_iff (x : Fin 2 → ℝ) : x ∈ P ↔ 0 ≤ x 1 ∧ x 1 ≤ 2 ∧ x 0 = -3 := by
  simp [P, mixedPrimal, A, b, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two]

private theorem dual_iff (y : Fin 2 → ℝ) : y ∈ D ↔ 0 ≤ y 0 ∧ 1 ≤ y 0 ∧ -2 = y 1 := by
  simp [D, mixedDual, A, c, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two]

-- Values 6 and 10 are feasible on the two sides but need not coincide away from optimality.
example : c ⬝ᵥ ![-3, 0] ≤ b ⬝ᵥ ![2, -2] := by
  exact mixed_weak_duality ((primal_iff _).mpr (by norm_num)) ((dual_iff _).mpr (by norm_num))

-- Invoke strong duality using those nonoptimal feasible points, then pin down the common
-- optimum by testing the primal and dual extremum claims at two other feasible points.
example : ∃ x ∈ P, ∃ y ∈ D, x 0 = -3 ∧ y 1 = -2 ∧ c ⬝ᵥ x = 8 ∧ b ⬝ᵥ y = 8 := by
  have hp : (![-3, 0] : Fin 2 → ℝ) ∈ P := (primal_iff _).mpr (by norm_num)
  have hd : (![2, -2] : Fin 2 → ℝ) ∈ D := (dual_iff _).mpr (by norm_num)
  obtain ⟨x, hx, y, hy, he, hmax, hmin⟩ := mixed_strong_duality ⟨_, hp⟩
    ⟨_, by rintro _ ⟨x', hx', rfl⟩; exact mixed_weak_duality hx' hd⟩
  have h₁ := isMaxOn_iff.mp hmax ![-3, 2] ((primal_iff _).mpr (by norm_num))
  have h₂ := isMinOn_iff.mp hmin ![1, -2] ((dual_iff _).mpr (by norm_num))
  have lo : (8 : ℝ) ≤ c ⬝ᵥ x := by convert h₁ using 1; norm_num [c, dotProduct, Fin.sum_univ_two]
  have hi : b ⬝ᵥ y ≤ (8 : ℝ) := by convert h₂ using 1; norm_num [b, dotProduct, Fin.sum_univ_two]
  have hv := le_antisymm (he.le.trans hi) lo
  exact ⟨x, hx, y, hy, ((primal_iff x).mp hx).2.2, ((dual_iff y).mp hy).2.2.symm, hv, he.symm.trans hv⟩

end MathlibExtTest.Analysis.Convex.MixedFormDuality
