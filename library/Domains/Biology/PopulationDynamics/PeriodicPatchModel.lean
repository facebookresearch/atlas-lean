/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Instances.Matrix

/-!
# A linear patch model with periodic local growth rates

On `N` patches with local growth rates `r_1, …, r_N`, a dispersal matrix `L` and a dispersal rate
`m`, the patch model at frequency `ω` is the linear system `x' = [R(ωt) + mL] x`, where
`R(θ) = diag(r_1(θ), …, r_N(θ))`. This module defines its coefficient matrix `phaseMatrix`, the
principal fundamental matrix `principalFundamentalMatrix` of a continuous linear system, and the
principal Floquet exponent `floquetExponent`, `(ω / 2π) ln ρ(X(2π/ω))` with the spectral radius
`ρ` taken over `ℂ`. It proves that the coefficient is continuous when the rates are, and that for
a symmetric `L` the matrices `D + mL`, for a diagonal `D`, and `R(θ) + mL` are Hermitian.
-/

@[expose] public section

open scoped Matrix

namespace Domains.Biology.PopulationDynamics.PeriodicPatchModel

/-- **Coefficient matrix of the periodic patch model.** For local growth rates
$r_1, \dots, r_N : \mathbb R \to \mathbb R$ on $N$ patches, a real $N \times N$ dispersal matrix
$L$, a dispersal rate $m \in \mathbb R$ and a phase $\theta \in \mathbb R$, the coefficient matrix
at $\theta$ is $R(\theta) + mL$, where $R(\theta)$ is the diagonal matrix with diagonal entries
$r_1(\theta), \dots, r_N(\theta)$, the growth rates at $\theta$. The patch model at frequency
$\omega$ is the linear system $x' = [R(\omega t) + mL]\,x$.

Source: [G. Katriel, *Dispersal-induced growth in a time-periodic environment* (Sections 2.1,
3.1 and 4; lemma and equation numbers follow the preprint arXiv:2104.01589)
(not read; unverified)][katriel2022dispersal]. -/
noncomputable def phaseMatrix {N : ℕ} (r : Fin N → ℝ → ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
    (m θ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal (fun i => r i θ) + m • L

-- The coefficient `t ↦ R(ωt) + mL` of the patch model is continuous.
theorem continuous_phaseMatrix {N : ℕ} {r : Fin N → ℝ → ℝ} (hr : ∀ i, Continuous (r i))
    (L : Matrix (Fin N) (Fin N) ℝ) (m ω : ℝ) :
    Continuous fun t => phaseMatrix r L m (ω * t) :=
  (Continuous.matrix_diagonal (continuous_pi fun i =>
    (hr i).comp (continuous_const.mul continuous_id))).add continuous_const

/-- **Principal fundamental matrix of a linear system.** For a continuous map $A$ from
$\mathbb R$ to the real $N \times N$ matrices and an initial time $t_0 \in \mathbb R$, the
principal fundamental matrix of $x' = A(t)\,x$ is a map $X$ from $\mathbb R$ to the real
$N \times N$ matrices with $X(t_0) = I$ and $X'(t) = A(t)\,X(t)$ for every $t$. It is the one
chosen by the existence theorem
`MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system`,
which also states that, for every $x_0 \in \mathbb R^N$, $t \mapsto X(t)\,x_0$ is the unique
solution of $x' = A(t)\,x$ with $x(t_0) = x_0$.

Source: [G. Teschl, *Ordinary Differential Equations and Dynamical Systems* (Section 3.4)
(not read; unverified)][teschl2012ode]. -/
noncomputable def principalFundamentalMatrix {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (t₀ : ℝ) (hA : Continuous A) : ℝ → Matrix (Fin N) (Fin N) ℝ :=
  Classical.choose
    (MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted.fundamental_matrix_linear_system
      A t₀ hA)

/-- **Principal Floquet exponent of the periodic patch model.** For continuous local growth rates
$r_1, \dots, r_N$, a real $N \times N$ dispersal matrix $L$, a dispersal rate $m$ and a frequency
$\omega$, let $X$ be the principal fundamental matrix (`principalFundamentalMatrix`) of the patch
model $x' = [R(\omega t) + mL]\,x$ with $X(0) = I$, where $R(\theta) + mL$ is its coefficient
matrix (`phaseMatrix`). The exponent is

$$\Lambda(m, \omega) = \frac{\omega}{2\pi} \ln \rho\big(X(2\pi/\omega)\big),$$

where $\rho$ is the spectral radius of a real matrix viewed as a complex matrix. When every $r_i$
is $2\pi$-periodic and $\omega > 0$, the coefficient $t \mapsto R(\omega t) + mL$ is periodic
with period $T = 2\pi/\omega$, $X(T)$ is the monodromy matrix of the system, its eigenvalues are
the Floquet multipliers, and $\Lambda$ is the principal Floquet exponent: the logarithm of the
largest modulus of a Floquet multiplier, divided by $T$. Outside that setting the formula still
defines a real number without this reading; for $\omega = 0$ it is $0$.

Source: [G. Katriel, *Dispersal-induced growth in a time-periodic environment* (Sections 2.1,
3.1 and 4; lemma and equation numbers follow the preprint arXiv:2104.01589)
(not read; unverified)][katriel2022dispersal]. -/
noncomputable def floquetExponent {N : ℕ} (r : Fin N → ℝ → ℝ) (hr : ∀ i, Continuous (r i))
    (L : Matrix (Fin N) (Fin N) ℝ) (m ω : ℝ) : ℝ :=
  ω / (2 * Real.pi) * Real.log (spectralRadius ℂ
    ((principalFundamentalMatrix (fun t => phaseMatrix r L m (ω * t)) 0
      (continuous_phaseMatrix hr L m ω) (2 * Real.pi / ω)).map (algebraMap ℝ ℂ))).toReal

-- `D + mL` is symmetric, hence Hermitian, for a diagonal `D` and a symmetric `L`.
theorem isHermitian_diagonal_add_smul {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hsymm : L.IsSymm)
    (d : Fin N → ℝ) (m : ℝ) : (Matrix.diagonal d + m • L).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_diagonal _).add (hsymm.smul m))

-- `R(θ) + mL` is symmetric, hence Hermitian, for a symmetric `L`.
theorem isHermitian_phaseMatrix {N : ℕ} (r : Fin N → ℝ → ℝ) {L : Matrix (Fin N) (Fin N) ℝ}
    (hsymm : L.IsSymm) (m θ : ℝ) : (phaseMatrix r L m θ).IsHermitian :=
  isHermitian_diagonal_add_smul hsymm (fun i => r i θ) m

-- The two-patch dispersal matrix `L = [[-1, 1], [1, -1]]` is symmetric.
theorem isSymm_twoPatchDispersal : (!![-1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

end Domains.Biology.PopulationDynamics.PeriodicPatchModel

end
