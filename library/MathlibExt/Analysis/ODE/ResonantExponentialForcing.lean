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
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.Analysis.ODE.CaratheodoryLinearSystem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix

/-!
# Resonant exponential response in a triangular planar system

The forced planar system $x_1' = -x_1 + e^t$, $x_2' = -2 x_1 + x_2 + t$, that is
$x' = A x + (e^t, t)$ with $A = \begin{pmatrix} -1 & 0 \\ -2 & 1 \end{pmatrix}$, has the particular
solution $x_1 = \frac12 e^t$, $x_2 = -t e^t - t - 1$ and the general solution
$x_1 = \frac12 e^t + c_1 e^{-t}$, $x_2 = -t e^t - t - 1 + c_1 e^{-t} + c_2 e^t$. The input $e^t$
resonates with the eigenvalue $1$ of $A$, whose eigenvectors are the nonzero multiples of
$(0, 1)$, so a trial solution $a e^t + b\, t e^t + c\, t + d$ needs both exponential terms: without
$a e^t$ the first equation already fails, and without $b\, t e^t$ the two equations cannot hold
together.

## Main statements

* `MathlibExt.Analysis.ODE.resonant_triangular_system_iff`: the general solution.
* `MathlibExt.Analysis.ODE.resonant_triangular_system_particular`: the particular solution.
* `MathlibExt.Analysis.ODE.resonant_trial_without_exp_term_fails` and
  `MathlibExt.Analysis.ODE.resonant_trial_without_time_exp_term_fails`: neither exponential term
  of the trial solution can be dropped.
* `MathlibExt.Analysis.ODE.hasEigenvector_resonant_triangular_matrix_iff`: the eigenvectors of
  $A$, acting on $\mathbb{R}^2$ by `MathlibExt.Analysis.ODE.Caratheodory.matrixOperator`.

## Implementation notes

The derivatives in the system are Mathlib's `deriv`, with differentiability at every time asked for
explicitly in the general solution. The formulas are checked by differentiating them. That every
solution is one of them follows from the uniqueness clause of
`MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system`:
the difference between a solution and the formula with the same initial values solves the
homogeneous system $z' = A z$ with $z(0) = 0$, so it vanishes. The two statements about trial
solutions evaluate the equations at the times $0$, $1$, $2$ and $3$ and use $e \ne 1$. The source
finds the particular solution by undetermined coefficients and the homogeneous solutions from the
eigenvectors of $A$.

## References

* [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.3, pp. 182–184)][lebl2026diffyqs]
-/

@[expose] public section

open Real

namespace MathlibExt.Analysis.ODE

open Caratheodory

-- The formulas of the general solution have the derivatives that the two equations ask for.
private theorem hasDerivAt_resonant (c₁ c₂ t : ℝ) :
    HasDerivAt (fun t => exp t / 2 + c₁ * exp (-t)) (-(exp t / 2 + c₁ * exp (-t)) + exp t) t ∧
      HasDerivAt (fun t => -t * exp t - t - 1 + c₁ * exp (-t) + c₂ * exp t)
        (-2 * (exp t / 2 + c₁ * exp (-t)) +
          (-t * exp t - t - 1 + c₁ * exp (-t) + c₂ * exp t) + t) t := by
  have hm : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  constructor
  · exact (((hasDerivAt_exp t).div_const 2).add (hm.const_mul c₁)).congr_deriv (by ring)
  · have h1 : HasDerivAt (fun t : ℝ => -t * exp t) (-1 * exp t + -t * exp t) t :=
      (hasDerivAt_neg t).mul (hasDerivAt_exp t)
    exact ((((h1.sub (hasDerivAt_id t)).sub_const 1).add (hm.const_mul c₁)).add
      ((hasDerivAt_exp t).const_mul c₂)).congr_deriv (by ring)

-- A solution of the homogeneous system `z₁' = -z₁`, `z₂' = -2 z₁ + z₂` that starts at zero is
-- zero, by the uniqueness clause for the fundamental matrix of the constant matrix `A`.
private theorem homogeneous_eq_zero {z₁ z₂ : ℝ → ℝ}
    (hz : ∀ t, HasDerivAt z₁ (-z₁ t) t ∧ HasDerivAt z₂ (-2 * z₁ t + z₂ t) t)
    (h₁ : z₁ 0 = 0) (h₂ : z₂ 0 = 0) : z₁ = 0 ∧ z₂ = 0 := by
  obtain ⟨_, -, -, -, hsol⟩ :=
    LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      (fun _ : ℝ => !![(-1 : ℝ), 0; -2, 1]) 0 continuous_const
  obtain ⟨x, -, -, -, huniq⟩ := hsol 0
  have lift : ∀ {y₁ y₂ : ℝ → ℝ}, (∀ t, HasDerivAt y₁ (-y₁ t) t ∧
      HasDerivAt y₂ (-2 * y₁ t + y₂ t) t) → ∀ t, HasDerivAt (fun t => ![y₁ t, y₂ t])
        ((!![(-1 : ℝ), 0; -2, 1]).mulVec ![y₁ t, y₂ t]) t := by
    intro y₁ y₂ hy t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · have e : (!![(-1 : ℝ), 0; -2, 1]).mulVec ![y₁ t, y₂ t] 0 = -y₁ t := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hy t).1.congr_deriv e.symm
    · have e : (!![(-1 : ℝ), 0; -2, 1]).mulVec ![y₁ t, y₂ t] 1 = -2 * y₁ t + y₂ t := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact (hy t).2.congr_deriv e.symm
  have ez : (fun t => ![z₁ t, z₂ t]) = x :=
    huniq _ (by rw [h₁, h₂]; ext i; fin_cases i <;> rfl) (lift hz)
  have e0 : (fun t => ![(0 : ℝ → ℝ) t, (0 : ℝ → ℝ) t]) = x :=
    huniq _ (by ext i; fin_cases i <;> rfl) (lift fun t => ⟨by simp, by simp⟩)
  have e := ez.trans e0.symm
  exact ⟨funext fun t => by simpa using congrFun (congrFun e t) 0,
    funext fun t => by simpa using congrFun (congrFun e t) 1⟩

/-- **Resonant exponential response in a triangular planar system.** Real functions $x_1$ and
$x_2$ on $\mathbb{R}$, differentiable at every time $t$, satisfy

$$x_1' = -x_1 + e^t, \qquad x_2' = -2 x_1 + x_2 + t$$

if and only if there are real constants $c_1$ and $c_2$ such that, for every $t$,

$$x_1(t) = \tfrac12 e^t + c_1 e^{-t}, \qquad x_2(t) = -t e^t - t - 1 + c_1 e^{-t} + c_2 e^t.$$

Source: [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.3, pp. 182–184)][lebl2026diffyqs],
which finds this general solution; the check that every such pair solves the system, which the
text leaves as an exercise, and the proof that every solution has this form are derived here. -/
theorem resonant_triangular_system_iff {x₁ x₂ : ℝ → ℝ} :
    (∀ t, DifferentiableAt ℝ x₁ t ∧ DifferentiableAt ℝ x₂ t ∧
        deriv x₁ t = -x₁ t + exp t ∧ deriv x₂ t = -2 * x₁ t + x₂ t + t) ↔
      ∃ c₁ c₂ : ℝ, x₁ = (fun t => exp t / 2 + c₁ * exp (-t)) ∧
        x₂ = (fun t => -t * exp t - t - 1 + c₁ * exp (-t) + c₂ * exp t) := by
  constructor
  · intro hsys
    set c₁ := x₁ 0 - 1 / 2 with hc₁
    set c₂ := x₂ 0 + 1 - c₁ with hc₂
    refine ⟨c₁, c₂, ?_⟩
    have hz : ∀ t, HasDerivAt (fun t => x₁ t - (exp t / 2 + c₁ * exp (-t)))
        (-(x₁ t - (exp t / 2 + c₁ * exp (-t)))) t ∧
        HasDerivAt (fun t => x₂ t - (-t * exp t - t - 1 + c₁ * exp (-t) + c₂ * exp t))
        (-2 * (x₁ t - (exp t / 2 + c₁ * exp (-t))) +
          (x₂ t - (-t * exp t - t - 1 + c₁ * exp (-t) + c₂ * exp t))) t := by
      intro t
      obtain ⟨d₁, d₂, e₁, e₂⟩ := hsys t
      obtain ⟨g₁, g₂⟩ := hasDerivAt_resonant c₁ c₂ t
      exact ⟨(d₁.hasDerivAt.sub g₁).congr_deriv (by rw [e₁]; ring),
        (d₂.hasDerivAt.sub g₂).congr_deriv (by rw [e₂]; ring)⟩
    obtain ⟨h1, h2⟩ := homogeneous_eq_zero hz (by simp [hc₁]) (by simp [hc₂, hc₁])
    exact ⟨funext fun t => by simpa [sub_eq_zero] using congrFun h1 t,
      funext fun t => by simpa [sub_eq_zero] using congrFun h2 t⟩
  · rintro ⟨c₁, c₂, rfl, rfl⟩ t
    obtain ⟨g₁, g₂⟩ := hasDerivAt_resonant c₁ c₂ t
    exact ⟨g₁.differentiableAt, g₂.differentiableAt, g₁.deriv, g₂.deriv⟩

/-- **Particular solution of the resonant triangular system.** The functions
$x_1(t) = \frac12 e^t$ and $x_2(t) = -t e^t - t - 1$ satisfy
$x_1' = -x_1 + e^t$ and $x_2' = -2 x_1 + x_2 + t$ at every real time $t$.

Source: [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.3, pp. 183–184)][lebl2026diffyqs],
which finds it by undetermined coefficients; the check, which the text leaves as an exercise, is
derived here. -/
theorem resonant_triangular_system_particular (t : ℝ) :
    deriv (fun t => exp t / 2) t = -(exp t / 2) + exp t ∧
      deriv (fun t => -t * exp t - t - 1) t = -2 * (exp t / 2) + (-t * exp t - t - 1) + t := by
  obtain ⟨g₁, g₂⟩ := hasDerivAt_resonant 0 0 t
  simp only [zero_mul, add_zero] at g₁ g₂
  exact ⟨g₁.deriv, g₂.deriv⟩

/-- **A trial solution without the exponential term misses the first component.** For all real
$b$, $c$ and $d$, the function $x_1(t) = b\, t e^t + c\, t + d$ does not satisfy
$x_1' = -x_1 + e^t$ at every real time $t$. Here $x_1$ is the first component of a trial solution
$b\, t e^t + c\, t + d$ of the system, with vectors $b$, $c$ and $d$.

Source: derived here, after the remark of [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.3,
p. 184)][lebl2026diffyqs] that both exponential terms of the trial solution are needed. -/
theorem resonant_trial_without_exp_term_fails (b c d : ℝ) :
    ¬∀ t, deriv (fun t => b * t * exp t + c * t + d) t = -(b * t * exp t + c * t + d) + exp t := by
  intro h
  have g : ∀ t : ℝ, (2 * b * t + b - 1) * exp t + c * t + (c + d) = 0 := by
    intro t
    have hd : HasDerivAt (fun t => b * t * exp t + c * t + d)
        (b * exp t + b * t * exp t + c) t :=
      (((((hasDerivAt_id t).const_mul b).mul (hasDerivAt_exp t)).add
        ((hasDerivAt_id t).const_mul c)).add_const d).congr_deriv (by simp only [id]; ring)
    have := h t
    rw [hd.deriv] at this
    linarith
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  rw [exp_zero] at g0
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add] at g2
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, exp_add, exp_add] at g3
  have hE : exp 1 - 1 ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [exp_eq_one_iff] at h
    norm_num at h
  have k1 : (b * (5 * exp 1 - 1) - (exp 1 - 1)) * (exp 1 - 1) = 0 := by
    linear_combination g2 - 2 * g1 + g0
  have k2 : (b * (7 * exp 1 - 3) - (exp 1 - 1)) * ((exp 1 - 1) * exp 1) = 0 := by
    linear_combination g3 - 2 * g2 + g1
  have l1 : b * (5 * exp 1 - 1) = exp 1 - 1 := by
    have := (mul_eq_zero.mp k1).resolve_right hE
    linarith
  have l2 : b * (7 * exp 1 - 3) = exp 1 - 1 := by
    have := (mul_eq_zero.mp k2).resolve_right (mul_ne_zero hE (exp_pos 1).ne')
    linarith
  have hb : b * (2 * (exp 1 - 1)) = 0 := by linear_combination l2 - l1
  have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right (mul_ne_zero two_ne_zero hE)
  rw [hb0, zero_mul] at l1
  exact hE l1.symm

/-- **A trial solution without the time-multiplied exponential term fails.** For all real
$a_1, a_2, c_1, c_2, d_1, d_2$, the functions $x_1(t) = a_1 e^t + c_1 t + d_1$ and
$x_2(t) = a_2 e^t + c_2 t + d_2$ do not satisfy both $x_1' = -x_1 + e^t$ and
$x_2' = -2 x_1 + x_2 + t$ at every real time $t$.

Source: derived here, after the remark of [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.3,
p. 184)][lebl2026diffyqs] that both exponential terms of the trial solution are needed. -/
theorem resonant_trial_without_time_exp_term_fails (a₁ a₂ c₁ c₂ d₁ d₂ : ℝ) :
    ¬∀ t, deriv (fun t => a₁ * exp t + c₁ * t + d₁) t = -(a₁ * exp t + c₁ * t + d₁) + exp t ∧
      deriv (fun t => a₂ * exp t + c₂ * t + d₂) t =
        -2 * (a₁ * exp t + c₁ * t + d₁) + (a₂ * exp t + c₂ * t + d₂) + t := by
  intro h
  have hd : ∀ a c d t : ℝ, deriv (fun t => a * exp t + c * t + d) t = a * exp t + c := by
    intro a c d t
    have h' : HasDerivAt (fun t => a * exp t + c * t + d) (a * exp t + c) t :=
      ((((hasDerivAt_exp t).const_mul a).add ((hasDerivAt_id t).const_mul c)).add_const
        d).congr_deriv (by ring)
    exact h'.deriv
  have g : ∀ t : ℝ, (2 * a₁ - 1) * exp t + c₁ * t + (c₁ + d₁) = 0 ∧
      -2 * a₁ * exp t + (c₂ - 2 * c₁ + 1) * t + (d₂ - 2 * d₁ - c₂) = 0 := by
    intro t
    obtain ⟨h1, h2⟩ := h t
    rw [hd] at h1 h2
    constructor <;> linarith
  obtain ⟨p0, q0⟩ := g 0
  obtain ⟨p1, q1⟩ := g 1
  obtain ⟨p2, q2⟩ := g 2
  rw [exp_zero] at p0 q0
  rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add] at p2 q2
  have hE : exp 1 - 1 ≠ 0 := sub_ne_zero.mpr fun h => by
    rw [exp_eq_one_iff] at h
    norm_num at h
  have hsq : (exp 1 - 1) * (exp 1 - 1) ≠ 0 := mul_ne_zero hE hE
  have ha : 2 * a₁ - 1 = 0 :=
    (mul_eq_zero.mp (show (2 * a₁ - 1) * ((exp 1 - 1) * (exp 1 - 1)) = 0 by
      linear_combination p2 - 2 * p1 + p0)).resolve_right hsq
  have hb : -2 * a₁ = 0 :=
    (mul_eq_zero.mp (show (-2 * a₁) * ((exp 1 - 1) * (exp 1 - 1)) = 0 by
      linear_combination q2 - 2 * q1 + q0)).resolve_right hsq
  linarith

/-- **The eigenvectors of the triangular matrix.** Let
$A = \begin{pmatrix} -1 & 0 \\ -2 & 1 \end{pmatrix}$ act on $\mathbb{R}^2$ by matrix
multiplication. A vector $v = (v_1, v_2)$ is an eigenvector of $A$ for the eigenvalue $\mu$ if and
only if either $\mu = -1$, $v \ne 0$ and $v_1 = v_2$, or $\mu = 1$, $v \ne 0$ and $v_1 = 0$: the
eigenvectors are the nonzero multiples of $(1, 1)$, for $-1$, and of $(0, 1)$, for $1$.

Source: [J. Lebl, *Notes on Diffy Qs* (§3.9.1, Example 3.9.3, p. 182)][lebl2026diffyqs], which
gives these eigenvalues and eigenvectors; that $A$ has no others is derived here. -/
theorem hasEigenvector_resonant_triangular_matrix_iff (μ : ℝ) (v : Fin 2 → ℝ) :
    Module.End.HasEigenvector
        (matrixOperator !![(-1 : ℝ), 0; -2, 1] : Module.End ℝ (Fin 2 → ℝ)) μ v ↔
      (μ = -1 ∧ v ≠ 0 ∧ v 0 = v 1) ∨ (μ = 1 ∧ v ≠ 0 ∧ v 0 = 0) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  simp only [ContinuousLinearMap.coe_coe, matrixOperator_apply]
  constructor
  · rintro ⟨hv, hne⟩
    have e0 : -v 0 = μ * v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have e1 : -2 * v 0 + v 1 = μ * v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hne (funext fun i => by fin_cases i <;> simp [h0, h1])
      rw [h0] at e1
      exact Or.inr ⟨mul_right_cancel₀ h1 (show μ * v 1 = 1 * v 1 by linarith), hne, h0⟩
    · have hμ : μ = -1 := mul_right_cancel₀ h0 (show μ * v 0 = -1 * v 0 by linarith)
      subst hμ
      exact Or.inl ⟨rfl, hne, by linarith⟩
  · rintro (⟨rfl, hne, h01⟩ | ⟨rfl, hne, h0⟩)
    · refine ⟨?_, hne⟩
      funext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
        ring
    · refine ⟨?_, hne⟩
      funext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]

end MathlibExt.Analysis.ODE
