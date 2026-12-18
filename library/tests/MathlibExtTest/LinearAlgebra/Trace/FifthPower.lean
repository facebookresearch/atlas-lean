/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Trace.FifthPower
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module LinearMap Matrix Complex

noncomputable section

private abbrev d : Fin 4 → ℂ := ![I, I, -1, 0]
private abbrev D : Matrix (Fin 4) (Fin 4) ℂ := diagonal d

-- The repeated root i contributes twice; the zero eigenvalue is allowed since T need not
-- have fourth power one. Check both integer coordinates of the witness supplied by the theorem.
example : ∃ z : GaussianInt, trace ℂ _ (toLinAlgEquiv' D) = (z : ℂ) ∧ z.re = -1 ∧ z.im = 2 := by
  have hd (j : Fin 4) : d j ^ 5 = d j := by
    fin_cases j <;> norm_num [d, pow_succ I 4, I_pow_four]
  have hD : D ^ 5 = D := by rw [diagonal_pow]; exact congrArg diagonal (funext hd)
  obtain ⟨z, hz⟩ := End.exists_gaussianInt_trace_of_pow_five (toLinAlgEquiv' D)
    (by rw [← map_pow, hD])
  refine ⟨z, hz, ?_⟩
  have ht : trace ℂ _ (toLinAlgEquiv' D) = -1 + 2 * I := by
    change trace ℂ _ (toLin' D) = _
    rw [Matrix.trace_toLin'_eq, Matrix.trace_diagonal]; norm_num [d, Fin.sum_univ_succ]; ring
  have he : (z : ℂ) = ((⟨-1, 2⟩ : GaussianInt) : ℂ) := by
    rw [← hz, ht, GaussianInt.toComplex_def']; norm_num
  exact (GaussianInt.toComplex_inj.mp he) ▸ ⟨rfl, rfl⟩

-- Empty spectrum: the unique Gaussian integer representing the trace is zero.
example (T : End ℂ (Fin 0 → ℂ)) : ∃ z : GaussianInt, trace ℂ _ T = (z : ℂ) ∧ z = 0 := by
  obtain ⟨z, hz⟩ := End.exists_gaussianInt_trace_of_pow_five T (Subsingleton.elim _ _)
  refine ⟨z, hz, GaussianInt.toComplex_eq_zero.mp ?_⟩
  rw [← hz, Subsingleton.elim T (0 : End ℂ (Fin 0 → ℂ)), map_zero]
