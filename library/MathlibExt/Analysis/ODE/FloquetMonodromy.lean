/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Monodromy matrices, Floquet multipliers and Floquet exponents -/

public section

namespace MathlibExt.Analysis.ODE

open LinearSystemFundamentalMatrixWanted (fundamental_matrix_linear_system)

/-- A positive-dimensional real linear ODE with continuous periodic coefficients and a
specified positive period, not necessarily the least period. -/
structure PeriodicLinearSystem (n : ℕ) where
  /-- The system has at least one component. -/
  dimension_pos : 0 < n
  /-- The time-dependent coefficient matrix in $x' = A(t)x$. -/
  coeff : ℝ → Matrix (Fin n) (Fin n) ℝ
  /-- The coefficient matrix is continuous. -/
  continuous_coeff : Continuous coeff
  /-- The specified period of the coefficient matrix. -/
  period : ℝ
  /-- The period is strictly positive. -/
  period_pos : 0 < period
  /-- The coefficient matrix is unchanged after translating by one period. -/
  periodic_coeff : Function.Periodic coeff period

namespace PeriodicLinearSystem

variable {n : ℕ} (S : PeriodicLinearSystem n)

/-- The principal matrix solution of the linear system, normalized to the identity at `t₀`. -/
noncomputable def principalMatrix (t₀ : ℝ) : ℝ → Matrix (Fin n) (Fin n) ℝ :=
  Classical.choose (fundamental_matrix_linear_system S.coeff t₀ S.continuous_coeff)

-- The principal matrix solution has the prescribed initial condition: the first part of
-- `fundamental_matrix_linear_system` for the chosen solution.
@[simp] theorem principalMatrix_self (t₀ : ℝ) : S.principalMatrix t₀ t₀ = 1 :=
  (Classical.choose_spec (fundamental_matrix_linear_system S.coeff t₀ S.continuous_coeff)).1

-- The principal matrix solves the homogeneous matrix ODE at every real time: the second part of
-- `fundamental_matrix_linear_system` for the chosen solution.
theorem hasDerivAt_principalMatrix (t₀ t : ℝ) :
    HasDerivAt (S.principalMatrix t₀) (S.coeff t * S.principalMatrix t₀ t) t :=
  (Classical.choose_spec (fundamental_matrix_linear_system S.coeff t₀ S.continuous_coeff)).2.1 t

-- Every principal matrix is invertible: the third part of `fundamental_matrix_linear_system` for
-- the chosen solution.
theorem isUnit_det_principalMatrix (t₀ t : ℝ) : IsUnit (S.principalMatrix t₀ t).det :=
  (Classical.choose_spec (fundamental_matrix_linear_system S.coeff t₀ S.continuous_coeff)).2.2.1 t

-- Applying the principal matrix to `x₀` gives the unique solution with initial value `x₀`.
theorem principalMatrix_mulVec_solves (t₀ : ℝ) (x₀ : Fin n → ℝ) :
    (∀ t, HasDerivAt (fun s ↦ (S.principalMatrix t₀ s).mulVec x₀)
      ((S.coeff t).mulVec ((S.principalMatrix t₀ t).mulVec x₀)) t) ∧
    ∀ x : ℝ → Fin n → ℝ, x t₀ = x₀ →
      (∀ t, HasDerivAt x ((S.coeff t).mulVec (x t)) t) →
      x = fun t ↦ (S.principalMatrix t₀ t).mulVec x₀ := by
  have h := Classical.choose_spec (fundamental_matrix_linear_system S.coeff t₀ S.continuous_coeff)
  obtain ⟨x, _, hdx, hx, hunique⟩ := h.2.2.2 x₀
  have heq : x = fun t ↦ (S.principalMatrix t₀ t).mulVec x₀ := funext hx
  refine ⟨?_, fun y hy hdy ↦ (hunique y hy hdy).trans heq⟩
  rw [heq] at hdx
  exact hdx

/-- **Monodromy matrix.** The value of the principal matrix solution based at `t₀` after one
period of the coefficients.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§3.6, equation (3.119), p. 91 of the author's preliminary version)][teschl2012ode]. -/
@[expose] noncomputable def monodromy (t₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  S.principalMatrix t₀ (t₀ + S.period)

-- The monodromy determinant is nonzero, hence a unit in `ℝ`.
theorem isUnit_det_monodromy (t₀ : ℝ) : IsUnit (S.monodromy t₀).det :=
  S.isUnit_det_principalMatrix t₀ (t₀ + S.period)

/-- **Floquet multipliers.** The complex eigenvalues of the monodromy matrix at `t₀`,
counted with algebraic multiplicity.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§3.6, paragraph following (3.127), p. 93 of the author's preliminary version)][teschl2012ode]. -/
@[expose] noncomputable def floquetMultipliers (t₀ : ℝ) : Multiset ℂ :=
  ((S.monodromy t₀).map (algebraMap ℝ ℂ)).charpoly.roots

/-- A choice of a complex scaled matrix logarithm of monodromy at every base time.
The choice is periodic, with the specified period of the system. No continuity of the
logarithm family is required.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§3.6, equation (3.121), p. 91 of the author's preliminary version)][teschl2012ode]. -/
structure FloquetLogarithm where
  /-- The family of scaled logarithms indexed by the base time. -/
  matrix : ℝ → Matrix (Fin n) (Fin n) ℂ
  /-- The chosen family has the system's period. -/
  periodic : Function.Periodic matrix S.period
  /-- Exponentiating the period-scaled logarithm recovers complexified monodromy. -/
  exp_eq (s : ℝ) : NormedSpace.exp ((S.period : ℂ) • matrix s) =
    (S.monodromy s).map (algebraMap ℝ ℂ)

/-- **Floquet exponents.** For a chosen periodic scaled logarithm of monodromy, these are
its complex eigenvalues at `t₀`, counted with algebraic multiplicity. They are relative to
the choice of logarithm.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems*
(§3.6, paragraph following (3.127), p. 93 of the author's preliminary version)][teschl2012ode]. -/
@[expose] noncomputable def FloquetLogarithm.floquetExponents {R : PeriodicLinearSystem n}
    (Q : R.FloquetLogarithm) (t₀ : ℝ) : Multiset ℂ :=
  (Q.matrix t₀).charpoly.roots

-- The multipliers are the eigenvalues of the complexified monodromy: a corollary of
-- `Module.End.hasEigenvalue_iff_isRoot_charpoly`.
theorem mem_floquetMultipliers_iff (t₀ : ℝ) (ρ : ℂ) :
    ρ ∈ S.floquetMultipliers t₀ ↔
      Module.End.HasEigenvalue ((S.monodromy t₀).map (algebraMap ℝ ℂ)).toLin' ρ := by
  rw [floquetMultipliers, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

-- The exponents are the eigenvalues of the chosen scaled logarithm: a corollary of
-- `Module.End.hasEigenvalue_iff_isRoot_charpoly`.
theorem FloquetLogarithm.mem_floquetExponents_iff {R : PeriodicLinearSystem n}
    (Q : R.FloquetLogarithm) (t₀ : ℝ) (γ : ℂ) :
    γ ∈ Q.floquetExponents t₀ ↔ Module.End.HasEigenvalue (Q.matrix t₀).toLin' γ := by
  rw [FloquetLogarithm.floquetExponents, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

end PeriodicLinearSystem

end MathlibExt.Analysis.ODE
