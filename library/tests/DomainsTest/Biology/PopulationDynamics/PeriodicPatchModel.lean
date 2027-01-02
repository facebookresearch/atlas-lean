/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.PeriodicPatchModel
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Periodic patch model tests

The coefficient matrix at a phase, its continuity for constant rates, the Hermitian matrices of
the two-patch model, the principal fundamental matrix at its initial time and its derivative, and
the principal Floquet exponent for equal constant rates without dispersal. -/

namespace DomainsTest.Biology.PopulationDynamics.PeriodicPatchModel

open Domains.Biology.PopulationDynamics.PeriodicPatchModel
open scoped Matrix

-- The coefficient matrix is the diagonal of the rates at the phase plus `m` times `L`.
example {N : ℕ} (r : Fin N → ℝ → ℝ) (L : Matrix (Fin N) (Fin N) ℝ) (m θ : ℝ) :
    phaseMatrix r L m θ = Matrix.diagonal (fun i => r i θ) + m • L :=
  rfl

-- With constant rates the coefficient is constant in time, hence continuous.
example (c : Fin 2 → ℝ) (m ω : ℝ) :
    Continuous fun t => phaseMatrix (fun i _ => c i) !![-1, 1; 1, -1] m (ω * t) :=
  continuous_phaseMatrix (fun _ => continuous_const) _ m ω

-- For the two-patch dispersal matrix, `D + mL` and `R(θ) + mL` are Hermitian.
example (d : Fin 2 → ℝ) (m : ℝ) :
    (Matrix.diagonal d + m • (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ)).IsHermitian :=
  isHermitian_diagonal_add_smul isSymm_twoPatchDispersal d m

example (r : Fin 2 → ℝ → ℝ) (m θ : ℝ) : (phaseMatrix r !![-1, 1; 1, -1] m θ).IsHermitian :=
  isHermitian_phaseMatrix r isSymm_twoPatchDispersal m θ

-- The principal fundamental matrix is the identity at its initial time and solves `X' = A X`.
example {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (t₀ : ℝ) (hA : Continuous A) :
    principalFundamentalMatrix A t₀ hA t₀ = 1 :=
  (Classical.choose_spec
    (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      A t₀ hA)).1

example {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ) (t₀ t : ℝ) (hA : Continuous A) :
    HasDerivAt (principalFundamentalMatrix A t₀ hA) (A t * principalFundamentalMatrix A t₀ hA t)
      t :=
  (Classical.choose_spec
    (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      A t₀ hA)).2.1 t

-- With the same constant rate `c` on every patch and no dispersal, every solution is
-- `t ↦ e^{ct} x₀`, so `X(t) = e^{ct} I` and the principal Floquet exponent is `c`.
example {N : ℕ} [NeZero N] (c m ω : ℝ) (hω : ω ≠ 0) :
    floquetExponent (fun (_ : Fin N) (_ : ℝ) => c) (fun _ => continuous_const) 0 m ω = c := by
  have hc : Continuous fun t => phaseMatrix (fun (_ : Fin N) (_ : ℝ) => c) 0 m (ω * t) :=
    continuous_phaseMatrix (fun _ => continuous_const) 0 m ω
  have hA : ∀ t, phaseMatrix (fun (_ : Fin N) (_ : ℝ) => c) 0 m (ω * t) =
      c • (1 : Matrix (Fin N) (Fin N) ℝ) := fun t => by
    simp [phaseMatrix, Matrix.smul_one_eq_diagonal]
  have hspec := Classical.choose_spec
    (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      _ 0 hc)
  set X := Classical.choose
    (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      _ 0 hc)
  have hX : ∀ t, X t = Real.exp (c * t) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    intro t
    refine Matrix.mulVec_injective (funext fun x₀ => ?_)
    obtain ⟨x, -, -, hxX, huniq⟩ := hspec.2.2.2 x₀
    have hy : (fun s => Real.exp (c * s) • x₀) = x := by
      refine huniq _ (by simp) fun s => ?_
      have h := HasDerivAt.smul_const
        (HasDerivAt.exp (HasDerivAt.const_mul c (hasDerivAt_id' s))) x₀
      have e : phaseMatrix (fun (_ : Fin N) (_ : ℝ) => c) 0 m (ω * s) *ᵥ (Real.exp (c * s) • x₀) =
          (Real.exp (c * s) * (c * 1)) • x₀ := by
        rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, mul_one, mul_comm]
      simpa only [e] using h
    rw [← hxX t, ← congrFun hy t, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hmap : (Real.exp (c * (2 * Real.pi / ω)) • (1 : Matrix (Fin N) (Fin N) ℝ)).map
      (algebraMap ℝ ℂ) = algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ)
        (Real.exp (c * (2 * Real.pi / ω)) : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  change ω / (2 * Real.pi) *
      Real.log (spectralRadius ℂ ((X (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))).toReal = c
  rw [hX, hmap]
  unfold spectralRadius
  rw [quasispectrum_eq_spectrum_union_zero, spectrum.scalar_eq, Set.union_singleton, iSup_insert,
    iSup_singleton]
  simp only [nnNorm_zero, ENNReal.coe_zero, zero_le, sup_of_le_right, ENNReal.coe_toReal,
    coe_nnNorm, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.log_exp]
  field_simp [Real.pi_ne_zero]

end DomainsTest.Biology.PopulationDynamics.PeriodicPatchModel
