/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.SparseIdentification
import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Column-scaling and coherence boundary tests -/

open Matrix SparseIdentification

namespace SparseIdentificationTest

-- Even a zero column contributes nothing before or after normalization.
example (q : Fin 2 → ℝ) : normalizeColumns (0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ q = 0 := by
  have h : normalizeColumns (0 : Matrix (Fin 1) (Fin 2) ℝ) = 0 := by
    ext i j
    change (NormedSpace.normalize (WithLp.toLp 2 (0 : Fin 1 → ℝ))) i = 0
    simp
  rw [h, zero_mulVec]

-- The unnormalized objective can prefer a two-term fit to a one-term fit: the three columns
-- are (1,0), (2,2), (2,-2). The competing costs are 1/2 and 1, respectively.
example : let A : Matrix (Fin 2) (Fin 3) ℝ := !![1, 2, 2; 0, 2, -2]
    let q : Fin 3 → ℝ := ![1, 0, 0]
    let r : Fin 3 → ℝ := ![0, 1/4, 1/4]
    A *ᵥ q = A *ᵥ r ∧ (∑ j, |r j|) < ∑ j, |q j| := by
  dsimp only
  constructor
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]

-- At the non-strict endpoint (one active column, coherence one), duplicate unit columns
-- have different one-sparse representations of equal ℓ₁ cost.
example : let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]
    let q : Fin 2 → ℝ := ![1, 0]
    let r : Fin 2 → ℝ := ![0, 1]
    A *ᵥ q = A *ᵥ r ∧ (∑ j, |r j|) = ∑ j, |q j| ∧ r ≠ q := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · norm_num [Fin.sum_univ_succ]
  · intro h
    have := congrFun h 0
    norm_num at this

-- One nonzero column of arbitrary length: there are no cross terms, and even the full
-- support satisfies the theorem with the positive coherence upper bound 1/2.
example (a : ℝ) (ha : a ≠ 0) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => a
    MathlibExt.Probability.Statistics.BasisPursuit.RestrictedNullspace (normalizeColumns A)
      Finset.univ := by
  intro A
  apply restrictedNullspace_normalizeColumns A (μ := 1 / 2)
  · intro j h
    exact ha (congrArg (fun z : EuclideanSpace ℝ (Fin 1) => z 0) h)
  · norm_num
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · norm_num

end SparseIdentificationTest
