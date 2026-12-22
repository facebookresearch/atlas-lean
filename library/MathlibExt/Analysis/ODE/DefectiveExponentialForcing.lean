/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import MathlibExt.Analysis.ODE.Duhamel

/-!
# Exponential forcing of a system with a defective decay mode

The planar system $x_1' + 5 x_1 - 3 x_2 = e^t$, $x_2' + 3 x_1 - x_2 = 0$ with $x_1(0) = 1$ and
$x_2(0) = 0$ has the unique solution $x_1(t) = (1 - 2t) e^{-2t}$,
$x_2(t) = \bigl(\frac13 - 2t\bigr) e^{-2t} - \frac13 e^t$. Written as $x' + P x = (e^t, 0)$, its
matrix $P = \begin{pmatrix} 5 & -3 \\ 3 & -1 \end{pmatrix}$ has the double eigenvalue $2$ with only
one independent eigenvector, which is why the linear factors in $t$ multiply $e^{-2t}$.

## Main statements

* `MathlibExt.Analysis.ODE.exponentially_forced_defective_system_iff`: a pair of differentiable
  functions solves the initial value problem if and only if it is the pair above.
* `MathlibExt.Analysis.ODE.charpoly_defective_decay_matrix`: the characteristic polynomial of $P$
  is $(X - 2)^2$.
* `MathlibExt.Analysis.ODE.hasEigenvector_defective_decay_matrix_iff`: the eigenvectors of $P$,
  acting on $\mathbb{R}^2$ by `MathlibExt.Analysis.ODE.Caratheodory.matrixOperator`, are the
  nonzero vectors with equal coordinates, all for the eigenvalue $2$.

## Implementation notes

The derivative in the system is Mathlib's `deriv`, with differentiability at every time asked for
explicitly. The solution is checked by differentiating the two formulas. Uniqueness comes from
`MathlibExt.Analysis.ODE.DuhamelWanted.duhamel_variation_of_constants`, applied in
$\mathbb{R}^2$ to the operator of $-P$ and the input $(e^t, 0)$: its last clause says that two
solutions with the same initial value agree. The source instead computes the solution from the
integrating-factor formula and the exponential of $P$. The characteristic polynomial is computed
from the trace and the determinant of $P$, and the eigenvectors by solving the two linear equations.

## References

* [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.1, pp. 178–179)][lebl2026diffyqs]
-/

@[expose] public section

open Real Polynomial

namespace MathlibExt.Analysis.ODE

open Caratheodory

-- The first formula has the derivative that the first equation asks for.
private theorem hasDerivAt_first (t : ℝ) :
    HasDerivAt (fun t => (1 - 2 * t) * exp (-2 * t))
      (exp t - 5 * ((1 - 2 * t) * exp (-2 * t)) +
        3 * ((1 / 3 - 2 * t) * exp (-2 * t) - 1 / 3 * exp t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => exp (-2 * t)) (exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  exact (h1.mul h2).congr_deriv (by ring)

-- The second formula has the derivative that the second equation asks for.
private theorem hasDerivAt_second (t : ℝ) :
    HasDerivAt (fun t => (1 / 3 - 2 * t) * exp (-2 * t) - 1 / 3 * exp t)
      (-3 * ((1 - 2 * t) * exp (-2 * t)) +
        ((1 / 3 - 2 * t) * exp (-2 * t) - 1 / 3 * exp t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 3 - 2 * t) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (1 / 3 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => exp (-2 * t)) (exp (-2 * t) * (-2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  exact ((h1.mul h2).sub ((hasDerivAt_exp t).const_mul (1 / 3 : ℝ))).congr_deriv (by ring)

-- Two solutions of the system with the same initial values agree, by the uniqueness clause of
-- Duhamel's formula for `x' = A x + (e^t, 0)` in `ℝ²`, with `A` the operator of `-P`.
private theorem solution_unique {x₁ x₂ y₁ y₂ : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x₁ (exp t - 5 * x₁ t + 3 * x₂ t) t ∧
      HasDerivAt x₂ (-3 * x₁ t + x₂ t) t)
    (hy : ∀ t, HasDerivAt y₁ (exp t - 5 * y₁ t + 3 * y₂ t) t ∧
      HasDerivAt y₂ (-3 * y₁ t + y₂ t) t)
    (h₁ : x₁ 0 = y₁ 0) (h₂ : x₂ 0 = y₂ 0) : x₁ = y₁ ∧ x₂ = y₂ := by
  have hbc : Continuous (fun t : ℝ => (![exp t, 0] : Fin 2 → ℝ)) := continuous_pi fun i => by
    fin_cases i
    · exact continuous_exp
    · exact continuous_const
  have lift : ∀ {z₁ z₂ : ℝ → ℝ}, (∀ t, HasDerivAt z₁ (exp t - 5 * z₁ t + 3 * z₂ t) t ∧
      HasDerivAt z₂ (-3 * z₁ t + z₂ t) t) → ∀ t, HasDerivAt (fun t => ![z₁ t, z₂ t])
        (matrixOperator !![(-5 : ℝ), 3; -3, 1] ![z₁ t, z₂ t] + ![exp t, 0]) t := by
    intro z₁ z₂ hz t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have e : (matrixOperator !![(-5 : ℝ), 3; -3, 1] ![z₁ t, z₂ t] + ![exp t, 0]) 0 =
          exp t - 5 * z₁ t + 3 * z₂ t := by
        simp only [Pi.add_apply, matrixOperator_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
        ring
      exact (hz t).1.congr_deriv e.symm
    · have e : (matrixOperator !![(-5 : ℝ), 3; -3, 1] ![z₁ t, z₂ t] + ![exp t, 0]) 1 =
          -3 * z₁ t + z₂ t := by
        simp only [Pi.add_apply, matrixOperator_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val']
        ring
      exact (hz t).2.congr_deriv e.symm
  obtain ⟨z, -, -, -, huniq⟩ := DuhamelWanted.duhamel_variation_of_constants
    (matrixOperator !![(-5 : ℝ), 3; -3, 1]) (fun t : ℝ => (![exp t, 0] : Fin 2 → ℝ)) 0
    ![x₁ 0, x₂ 0] hbc
  have ex : (fun t => ![x₁ t, x₂ t]) = z := huniq _ rfl (lift hx)
  have ey : (fun t => ![y₁ t, y₂ t]) = z := huniq _ (by rw [h₁, h₂]) (lift hy)
  have e := ex.trans ey.symm
  exact ⟨funext fun t => by simpa using congrFun (congrFun e t) 0,
    funext fun t => by simpa using congrFun (congrFun e t) 1⟩

/-- **Exponential forcing of a system with a defective decay mode.** Real functions $x_1$ and
$x_2$ on $\mathbb{R}$, differentiable at every time $t$, satisfy

$$x_1' + 5 x_1 - 3 x_2 = e^t, \qquad x_2' + 3 x_1 - x_2 = 0, \qquad x_1(0) = 1, \quad x_2(0) = 0$$

if and only if, for every $t$,

$$x_1(t) = (1 - 2t)\, e^{-2t}, \qquad x_2(t) = \Bigl(\frac13 - 2t\Bigr) e^{-2t} - \frac13 e^t.$$

Source: [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.1, pp. 178–179)][lebl2026diffyqs],
which derives the solution from the integrating-factor formula (3.6) and checks the first
equation; the checks of the second equation and of the initial values, which the text leaves as
exercises, and the uniqueness argument are derived here. -/
theorem exponentially_forced_defective_system_iff {x₁ x₂ : ℝ → ℝ} :
    ((∀ t, DifferentiableAt ℝ x₁ t ∧ DifferentiableAt ℝ x₂ t ∧
        deriv x₁ t + 5 * x₁ t - 3 * x₂ t = exp t ∧ deriv x₂ t + 3 * x₁ t - x₂ t = 0) ∧
        x₁ 0 = 1 ∧ x₂ 0 = 0) ↔
      x₁ = (fun t => (1 - 2 * t) * exp (-2 * t)) ∧
        x₂ = (fun t => (1 / 3 - 2 * t) * exp (-2 * t) - 1 / 3 * exp t) := by
  constructor
  · rintro ⟨hsys, h₁, h₂⟩
    have hx : ∀ t, HasDerivAt x₁ (exp t - 5 * x₁ t + 3 * x₂ t) t ∧
        HasDerivAt x₂ (-3 * x₁ t + x₂ t) t := fun t => by
      obtain ⟨d₁, d₂, e₁, e₂⟩ := hsys t
      exact ⟨d₁.hasDerivAt.congr_deriv (by linarith), d₂.hasDerivAt.congr_deriv (by linarith)⟩
    exact solution_unique hx (fun t => ⟨hasDerivAt_first t, hasDerivAt_second t⟩)
      (by rw [h₁]; simp) (by rw [h₂]; norm_num)
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun t => ⟨(hasDerivAt_first t).differentiableAt,
      (hasDerivAt_second t).differentiableAt, ?_, ?_⟩, by simp, by norm_num⟩
    · rw [(hasDerivAt_first t).deriv]; ring
    · rw [(hasDerivAt_second t).deriv]; ring

/-- **The characteristic polynomial of the decay matrix has a double root.** The characteristic
polynomial of the matrix $P = \begin{pmatrix} 5 & -3 \\ 3 & -1 \end{pmatrix}$, in the variable
$X$, is $(X - 2)^2$, that is, $2$ is its double root.

Source: [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.1, p. 178)][lebl2026diffyqs]. -/
theorem charpoly_defective_decay_matrix :
    (!![5, -3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly = (X - C 2) ^ 2 := by
  have htr : (!![5, -3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 4 := by
    simp [Matrix.trace_fin_two]; norm_num
  have hdet : (!![5, -3; 3, -1] : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by
    simp [Matrix.det_fin_two]; norm_num
  rw [Matrix.charpoly_fin_two, htr, hdet]
  simp only [map_ofNat]
  ring

/-- **The decay matrix has only one independent eigenvector.** Let
$P = \begin{pmatrix} 5 & -3 \\ 3 & -1 \end{pmatrix}$ act on $\mathbb{R}^2$ by matrix
multiplication. A vector $v = (v_1, v_2)$ is an eigenvector of $P$ for the eigenvalue $\mu$ if
and only if $\mu = 2$, $v \ne 0$ and $v_1 = v_2$: the eigenvectors are the nonzero multiples of
$(1, 1)$.

Source: [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.1, p. 178)][lebl2026diffyqs], where the
eigenvalue $2$ of $P$ has defect $1$; the eigenvectors are computed here. -/
theorem hasEigenvector_defective_decay_matrix_iff (μ : ℝ) (v : Fin 2 → ℝ) :
    Module.End.HasEigenvector
        (matrixOperator !![(5 : ℝ), -3; 3, -1] : Module.End ℝ (Fin 2 → ℝ)) μ v ↔
      μ = 2 ∧ v ≠ 0 ∧ v 0 = v 1 := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  simp only [ContinuousLinearMap.coe_coe, matrixOperator_apply]
  constructor
  · rintro ⟨hv, hne⟩
    have e0 : 5 * v 0 - 3 * v 1 = μ * v 0 := by
      have h0 := congrFun hv 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val'] at h0
      linarith
    have e1 : 3 * v 0 - v 1 = μ * v 1 := by
      have h1 := congrFun hv 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val'] at h1
      linarith
    have ha : (μ - 2) ^ 2 * v 0 = 0 := by linear_combination (-(1 + μ)) * e0 + 3 * e1
    have hb : (μ - 2) ^ 2 * v 1 = 0 := by linear_combination (-3) * e0 + (5 - μ) * e1
    have hμ : μ = 2 := by
      by_contra hμ
      have hsq : (μ - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hμ)
      have h0' : v 0 = 0 := (mul_eq_zero.mp ha).resolve_left hsq
      have h1' : v 1 = 0 := (mul_eq_zero.mp hb).resolve_left hsq
      exact hne (funext fun i => by fin_cases i <;> simp [h0', h1'])
    subst hμ
    exact ⟨rfl, hne, by linarith⟩
  · rintro ⟨rfl, hne, h01⟩
    refine ⟨?_, hne⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01] <;> ring

end MathlibExt.Analysis.ODE
