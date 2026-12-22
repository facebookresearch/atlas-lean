/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SylvesterIntegral
import Mathlib.Algebra.Algebra.Spectrum.Basic

/-! Tests for `Matrix.sylvester_integral_of_isHurwitz`.

* The matrix $-I$ is Hurwitz, for any nonempty finite index type.
* For $M = N = -I$ the map $X \mapsto MX + XN = -2X$ is bijective on real $2 \times 2$ matrices.
* For $M = N = -I$ and any $Q$, the matrix $-\frac12 Q$ solves $MX + XN = Q$, so by uniqueness it
  is the integral solution $P = -\int_0^\infty e^{-t} Q e^{-t} \, dt$, entry by entry.
* The entries of the integrand are integrable on $(0, \infty)$. -/

open MeasureTheory Set

namespace MathlibExtTest.LinearAlgebra.Matrix.SylvesterIntegral

-- The matrix `-I` is Hurwitz: its only complex eigenvalue is `-1`.
example {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (-(1 : Matrix ι ι ℝ)).IsHurwitz := by
  intro μ hμ
  have h : (-(1 : Matrix ι ι ℝ)).map (algebraMap ℝ ℂ) = algebraMap ℂ (Matrix ι ι ℂ) (-1) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.algebraMap_matrix_apply]
  rw [h, spectrum.scalar_eq] at hμ
  rw [Set.mem_singleton_iff.1 hμ]
  norm_num

-- For `M = N = -I`, the map `X ↦ MX + XN` is bijective on real `2 × 2` matrices.
example (hH : (-(1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitz) :
    Function.Bijective (fun X : Matrix (Fin 2) (Fin 2) ℝ =>
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) * X + X * -(1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
  (Matrix.sylvester_integral_of_isHurwitz hH hH).1

-- For `M = N = -I`, the integral solution is `-Q / 2`.
example {ι : Type} [Fintype ι] [DecidableEq ι] (hH : (-(1 : Matrix ι ι ℝ)).IsHurwitz)
    (Q : Matrix ι ι ℝ) :
    (-(1 / 2 : ℝ)) • Q = Matrix.of fun i j => -∫ t in Ioi (0 : ℝ),
      (NormedSpace.exp (t • -(1 : Matrix ι ι ℝ)) * Q * NormedSpace.exp (t • -(1 : Matrix ι ι ℝ)))
        i j := by
  refine ((Matrix.sylvester_integral_of_isHurwitz hH hH).2 Q).2 _ |>.1 ?_
  simp only [neg_mul, one_mul, mul_neg, mul_one]
  rw [← neg_add, ← add_smul, ← neg_smul]
  norm_num

-- Every entry of the integrand is integrable on `(0, ∞)`.
example {ι : Type} [Fintype ι] [DecidableEq ι] {M N : Matrix ι ι ℝ} (hM : M.IsHurwitz)
    (hN : N.IsHurwitz) (Q : Matrix ι ι ℝ) (i j : ι) :
    IntegrableOn (fun t : ℝ => (NormedSpace.exp (t • M) * Q * NormedSpace.exp (t • N)) i j)
      (Ioi 0) :=
  ((Matrix.sylvester_integral_of_isHurwitz hM hN).2 Q).1 i j

end MathlibExtTest.LinearAlgebra.Matrix.SylvesterIntegral
