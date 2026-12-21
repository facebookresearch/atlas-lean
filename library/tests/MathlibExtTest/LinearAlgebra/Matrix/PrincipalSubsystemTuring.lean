/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PrincipalSubsystemTuring
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the steady Turing instability from a wrong-sign principal minor

The activator–inhibitor Jacobian `!![1, -1; 3, -2]` is Hurwitz (characteristic polynomial
`z² + z + 1`), and its principal minor on the activator, the species other than the
inhibitor `1`, is the diagonal entry `1 > 0`, of the sign `(-1)²`. So it meets the hypotheses
of `Matrix.IsHurwitz.exists_steady_turing_of_wrong_sign_minor`.
-/

@[expose] public section

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.PrincipalSubsystemTuring

/-- An activator–inhibitor Jacobian: the activator `0` activates itself and the inhibitor `1`,
which inhibits both. -/
def activatorInhibitor : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 3, -2]

theorem activatorInhibitor_hurwitz : activatorInhibitor.IsHurwitz := by
  intro z hz
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, eval_charpoly] at hz
  have he : z ^ 2 + z + 1 = 0 := by
    have hd : ((scalar (Fin 2) z) - activatorInhibitor.map (algebraMap ℝ ℂ)).det =
        z ^ 2 + z + 1 := by
      norm_num [activatorInhibitor, Matrix.det_fin_two, scalar, diagonal, Matrix.map_apply]
      ring
    rwa [hd] at hz
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re,
    Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at hr hi
  by_contra h
  have hzre : 0 ≤ z.re := le_of_not_gt h
  have h2 : z.im * (2 * z.re + 1) = 0 := by linear_combination hi
  have hb : z.im = 0 := (mul_eq_zero.mp h2).resolve_right (by linarith)
  rw [hb] at hr
  nlinarith [sq_nonneg z.re]

theorem activatorInhibitor_minor : 0 < (-1) ^ 2 *
    (activatorInhibitor.submatrix (Subtype.val : ({1}ᶜ : Finset (Fin 2)) → Fin 2)
      Subtype.val).det := by
  rw [← det_piecewise_one_eq_submatrix_det]
  have hm : Matrix.of (({1}ᶜ : Finset (Fin 2)).piecewise activatorInhibitor.row
      (1 : Matrix (Fin 2) (Fin 2) ℝ).row) = !![1, -1; 0, 1] := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [activatorInhibitor, Finset.piecewise]
  rw [hm, det_fin_two]
  norm_num

/-- The theorem applies to the activator–inhibitor Jacobian with `j = 1`: the activator
subsystem has a positive real eigenvalue, and for every wavenumber `k ≠ 0`, a small common
diffusion coefficient of the activator and a large enough one of the inhibitor give a steady
Turing instability. -/
example :
    (∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ
      ((activatorInhibitor.submatrix (Subtype.val : ({1}ᶜ : Finset (Fin 2)) → Fin 2)
        (Subtype.val : ({1}ᶜ : Finset (Fin 2)) → Fin 2)).map (algebraMap ℝ ℂ))) ∧
      ∀ k : ℝ, k ≠ 0 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ δc : ℝ, 0 < δc ∧
        (0 : ℂ) ∈ spectrum ℂ ((activatorInhibitor -
          k ^ 2 • diagonal (Function.update (fun _ => ε) 1 δc)).map (algebraMap ℝ ℂ)) ∧
        ∀ δ : ℝ, δc < δ → ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ ((activatorInhibitor -
          k ^ 2 • diagonal (Function.update (fun _ => ε) 1 δ)).map (algebraMap ℝ ℂ)) :=
  activatorInhibitor_hurwitz.exists_steady_turing_of_wrong_sign_minor 1 activatorInhibitor_minor

end MathlibExtTest.LinearAlgebra.Matrix.PrincipalSubsystemTuring
