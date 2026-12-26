/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.GroverFixedPointSearch
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open FixedPointSearch Matrix Complex Finset
open scoped Matrix Kronecker

namespace FixedPointExamples

/-- Mark the two-dimensional subspace $|+\rangle\otimes\mathbb C^2$ of a pair of qubits. -/
private def mark : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℂ) • !![1, 1; 1, 1]) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)

private lemma marked : IsStarProjection mark := by
  refine ⟨?_, ?_⟩
  · change mark * mark = mark; ext ⟨a, b⟩ ⟨x, y⟩
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [mark, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  · change markᴴ = mark; ext ⟨a, b⟩ ⟨x, y⟩
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
      norm_num [mark, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.star_def]

-- The marked projector is genuinely rank two and not diagonal in the computational basis.
example : mark.rank = 2 ∧ mark (0, 0) (1, 0) = 1 / 2 := by
  have h : IsIdempotentElem mark.toLin' := by
    change mark.toLin' ∘ₗ mark.toLin' = mark.toLin'
    rw [← Matrix.toLin'_mul, show mark * mark = mark from marked.isIdempotentElem]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem mark.toLin').mpr h).trace
  rw [Matrix.trace_toLin'_eq] at ht
  have tr : mark.trace = 2 := by
    norm_num [Matrix.trace, mark, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [tr] at ht
  have hr : mark.rank = 2 := by
    rw [← Matrix.finrank_range_mulVecLin]
    exact_mod_cast ht.symm
  exact ⟨hr, by norm_num [mark, Matrix.one_apply]⟩

-- Starting at |00⟩ gives failure 1/2, 1/8 after one step, and 1/512 after four queries.
example : let s := Ket.basis ((0 : Fin 2), (0 : Fin 2))
    failure mark 1 s = 1 / 2 ∧ failure mark (improve 1 s mark marked) s = 1 / 8 ∧
    failure mark ((circuit 2).eval 1 s mark marked) s = 1 / 512 ∧ (circuit 2).queries = 4 := by
  intro s
  have h : failure mark 1 s = 1 / 2 := by
    norm_num [FixedPointSearch.failure, s, Ket.basis, Matrix.mulVec, dotProduct, mark,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.normSq_apply]
  rw [(one_step 1 s mark marked).2, (recursive_failure 1 s mark marked 2).2.1, h]
  norm_num [query_count 2 |>.2.2.2]

-- Adjointing a subcircuit does not erase the query it contains. The two explicit marked
-- leaves cost two even when the compiled product with its adjoint is the identity.
example : (Circuit.mul .marked (.adj .marked)).queries = 2 ∧ (circuit 3).queries = 13 := by
  decide

end FixedPointExamples
