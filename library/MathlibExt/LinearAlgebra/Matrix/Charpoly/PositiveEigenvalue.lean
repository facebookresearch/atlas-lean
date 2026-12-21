/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Positive eigenvalues of real matrices with negative determinant

A real square matrix of even size with negative determinant has a positive real eigenvalue: its
characteristic polynomial is monic and its value at `0` is the determinant, so it has a positive
root. Over `ℂ`, this eigenvalue has positive real part, which is the hypothesis of Lyapunov's
indirect method for the instability of an equilibrium: a linearization of even dimension with
negative determinant, such as a saddle in the plane, is unstable.

## Main results

* `Matrix.exists_pos_mem_spectrum_of_det_neg`: the statement above.

## Implementation notes

`Matrix.det_eq_sign_charpoly_coeff` gives `det A = (-1)^n * charpoly.coeff 0`, which is
`charpoly.eval 0` for even `n`. A monic real polynomial that is negative at `0` has a root `y ≥ 0`
by `Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg`, and `y ≠ 0`.
`Matrix.exists_re_pos_mem_spectrum_map_of_det_neg`, a supporting public lemma, gives the same
eigenvalue over `ℂ`.
-/

@[expose] public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A real matrix of even size with negative determinant has a positive eigenvalue.** Let $A$ be a
real square matrix indexed by a finite type of even cardinality. If $\det A < 0$, then $A$ has a
positive real eigenvalue.

Source: derived here. -/
theorem exists_pos_mem_spectrum_of_det_neg {A : Matrix n n ℝ} (hn : Even (Fintype.card n))
    (hA : A.det < 0) : ∃ μ : ℝ, 0 < μ ∧ μ ∈ spectrum ℝ A := by
  -- The characteristic polynomial of `A` is monic and its value at `0` is `det A`, so it has a
  -- positive root.
  have h0 : A.charpoly.eval 0 < 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have := Matrix.det_eq_sign_charpoly_coeff A
    rw [hn.neg_one_pow, one_mul] at this
    rwa [← this]
  obtain ⟨y, hy, hy0⟩ : ∃ y, A.charpoly.IsRoot y ∧ 0 ≤ y := by
    by_contra h
    push Not at h
    have := Polynomial.zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (P := A.charpoly) (x := 0)
      (fun y hy => h y hy) (by rw [(Matrix.charpoly_monic A).leadingCoeff]; norm_num)
    linarith
  have hypos : 0 < y := lt_of_le_of_ne hy0 fun h => by
    rw [← h] at hy
    exact absurd hy.eq_zero h0.ne
  exact ⟨y, hypos, Matrix.mem_spectrum_iff_isRoot_charpoly.2 hy⟩

-- Over `ℂ`, the positive eigenvalue of `exists_pos_mem_spectrum_of_det_neg` is an eigenvalue of `A`
-- with positive real part.
theorem exists_re_pos_mem_spectrum_map_of_det_neg {A : Matrix n n ℝ}
    (hn : Even (Fintype.card n)) (hA : A.det < 0) :
    ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re := by
  obtain ⟨y, hy, hspec⟩ := exists_pos_mem_spectrum_of_det_neg hn hA
  refine ⟨(y : ℂ), ?_, by simpa using hy⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hspec ⊢
  rw [Matrix.charpoly_map, Polynomial.IsRoot, Polynomial.eval_map]
  have : (y : ℂ) = algebraMap ℝ ℂ y := rfl
  rw [this, Polynomial.eval₂_hom, hspec.eq_zero, map_zero]

end Matrix
