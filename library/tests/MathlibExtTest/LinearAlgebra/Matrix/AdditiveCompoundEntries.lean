/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.AdditiveCompoundEntries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! # Tests for additive compound entries -/

open Matrix Finset Set.powersetCard

namespace AdditiveCompoundBoundary

-- The empty minor is constant, so its derivative is zero.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (s t : Set.powersetCard (Fin n) 0) :
    Matrix.additiveCompound 0 A s t = 0 := by
  simp [Matrix.additiveCompound, Matrix.compound_zero_apply]

-- At degree one, differentiation recovers the original oriented entry, including off diagonal.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    Matrix.additiveCompound 1 A (Set.powersetCard.ofSingleton i) (Set.powersetCard.ofSingleton j) =
      A i j := by
  unfold Matrix.additiveCompound
  simp_rw [Matrix.compound_singleton_apply]
  change deriv (fun z : ℂ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j + z * A i j) 0 = A i j
  simpa only [id_eq, one_mul] using
    (((hasDerivAt_id (0 : ℂ)).mul_const (A i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) ℂ) i j)).deriv

-- At top degree the one diagonal entry is the trace.
example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    let s : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
    Matrix.additiveCompound n A s s = A.trace := by
  let s : Set.powersetCard (Fin n) n := ⟨Finset.univ, by simp⟩
  exact (Matrix.additiveCompound_entry_formula A s s).1 rfl

end AdditiveCompoundBoundary

namespace AdditiveCompoundNumeric

open Set.powersetCard

private noncomputable def A : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 2 + 3 * Complex.I;
     0, 0, 0, 1;
     0, 0, 0, 1;
     5, 0, 0, 0]

private def pair (a b : Fin 4) (h : a < b) : Set.powersetCard (Fin 4) 2 :=
  ofFinEmbEquiv (OrderEmbedding.ofStrictMono ![a, b] (by simp [h]))

-- In rows {0,2} and columns {2,3}, the identity entry is at (1,0) of the minor.
private theorem crossing_minor (z : ℂ) :
    Matrix.compound 2 (1 + z • A) (pair 0 2 (by decide)) (pair 2 3 (by decide)) =
      z ^ 2 - z * (2 + 3 * Complex.I) := by
  simp only [Matrix.compound_apply, pair, Equiv.symm_apply_apply, Matrix.det_fin_two,
    Matrix.submatrix_apply]
  change (1 + z • A : Matrix _ _ ℂ) 0 2 * (1 + z • A) 2 3 -
    (1 + z • A) 0 3 * (1 + z • A) 2 2 = _
  norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, A, smul_eq_mul, pow_two]

private theorem crossing_deriv :
    HasDerivAt (fun z : ℂ ↦ Matrix.compound 2 (1 + z • A)
      (pair 0 2 (by decide)) (pair 2 3 (by decide))) (-(2 + 3 * Complex.I)) 0 := by
  simp only [crossing_minor]
  simpa [Pi.sub_def] using (hasDerivAt_pow 2 (0 : ℂ)).sub
    ((hasDerivAt_id (0 : ℂ)).mul_const (2 + 3 * Complex.I))

-- Neither dropping the cofactor sign nor reading the transposed entry gives a derivative.
example :
    let f := fun z : ℂ ↦ Matrix.compound 2 (1 + z • A)
      (pair 0 2 (by decide)) (pair 2 3 (by decide))
    ¬ HasDerivAt f (A 0 3) 0 ∧ ¬ HasDerivAt f (-(A 3 0)) 0 := by
  constructor <;> intro h <;>
    have he := congrArg Complex.im (crossing_deriv.unique h) <;> norm_num [A] at he

-- In rows {0,1} and columns {2,3}, there is no identity entry: the minor is exactly z².
private theorem disjoint_minor (z : ℂ) :
    Matrix.compound 2 (1 + z • A) (pair 0 1 (by decide)) (pair 2 3 (by decide)) = z ^ 2 := by
  simp only [Matrix.compound_apply, pair, Equiv.symm_apply_apply, Matrix.det_fin_two,
    Matrix.submatrix_apply]
  change (1 + z • A : Matrix _ _ ℂ) 0 2 * (1 + z • A) 1 3 -
    (1 + z • A) 0 3 * (1 + z • A) 1 2 = _
  norm_num [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, A, smul_eq_mul, pow_two]

example : HasDerivAt (fun z : ℂ ↦ Matrix.compound 2 (1 + z • A)
    (pair 0 1 (by decide)) (pair 2 3 (by decide))) 0 0 := by
  simp only [disjoint_minor]
  simpa using hasDerivAt_pow 2 (0 : ℂ)

-- Apply the general entry formula to the same crossing pair, independently computed above.
example : Matrix.additiveCompound 2 A (pair 0 2 (by decide)) (pair 2 3 (by decide)) =
    -(2 + 3 * Complex.I) := by
  let s := pair 0 2 (by decide)
  let t := pair 2 3 (by decide)
  have h := (Matrix.additiveCompound_entry_formula A s t).2.1 0 1
    (by simp only [s, t, pair, Equiv.symm_apply_apply]; decide +kernel)
    (by simp only [s, t, pair, Equiv.symm_apply_apply]; decide +kernel)
  simpa [s, t, pair, A] using h

end AdditiveCompoundNumeric
