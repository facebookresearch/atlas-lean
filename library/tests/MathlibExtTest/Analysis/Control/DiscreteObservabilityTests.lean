/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Control.DiscreteObservability
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

open Matrix

namespace MathlibExtTest.Analysis.Control.DiscreteObservability

open MathlibExt.Analysis.Control

-- With horizon zero the observability matrix has no rows: its rank is zero and its kernel is
-- every state.
example {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) :
    (observabilityMatrix A C 0).rank = 0 ∧
      LinearMap.ker (observabilityMatrix A C 0).mulVecLin = ⊤ := by
  refine ⟨Nat.le_zero.mp ?_, ?_⟩
  · simpa using Matrix.rank_le_card_height (observabilityMatrix A C 0)
  · ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_top, iff_true]
    ext ja
    exact ja.1.elim0

-- The conjugate transpose of the observability matrix is the reachability matrix of the
-- conjugate-transposed pair.
example (A : Matrix (Fin 2) (Fin 2) ℂ) (C : Matrix (Fin 1) (Fin 2) ℂ) :
    (observabilityMatrix A C 3)ᴴ = reachabilityMatrix Aᴴ Cᴴ 3 :=
  observabilityMatrix_conjTranspose A C 3

private def shift : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
private def sensor : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]
private def noInput : Matrix (Fin 2) (Fin 1) ℝ := 0

-- The first basis vector lies in the kernel of the two-block observability matrix of the shift
-- with the sensor reading the second coordinate.
private theorem first_mem_ker :
    ![(1 : ℝ), 0] ∈ LinearMap.ker (observabilityMatrix shift sensor 2).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, observabilityMatrix_mulVec]
  ext ja
  obtain ⟨j, a⟩ := ja
  fin_cases j <;> fin_cases a <;>
    simp [shift, sensor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- So the first basis vector and the zero state give the same outputs under zero input, the
-- output map is not injective, and the two-block observability matrix has rank less than two.
example : (observabilityMatrix shift sensor 2).rank ≠ 2 := by
  obtain ⟨h1, h1b, -⟩ := discrete_observability shift noInput sensor le_rfl
  intro hr
  have hmem : ![(1 : ℝ), 0] ∈ {x : Fin 2 → ℝ | ∀ k : Fin 2,
      sensor *ᵥ ControlTheory.tvTraj (fun _ => shift) (fun _ => noInput) 0 x k =
        sensor *ᵥ ControlTheory.tvTraj (fun _ => shift) (fun _ => noInput) 0 0 k} := by
    rw [h1b 2]
    exact first_mem_ker
  have h := (h1 2 0).2 hr (funext hmem)
  simpa using congrFun h 0

-- The rank condition at the horizon `n` has the same truth value as its transpose form.
example (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
    (C : Matrix (Fin 1) (Fin 2) ℝ) :
    (observabilityMatrix A C 2).rank = 2 ↔ (reachabilityMatrix Aᵀ Cᵀ 2).rank = 2 :=
  (discrete_observability A B C le_rfl).2.2.2.2.2.2.2

end MathlibExtTest.Analysis.Control.DiscreteObservability
