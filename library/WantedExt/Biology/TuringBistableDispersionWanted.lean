/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TuringCrossDiffusion
public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Dispersion relations of the bistable Turing examples

The growth rates of the Keller–Segel–Allee and biharmonic linearizations, and their Turing
instability for suitable parameters.
-/

@[expose] public section

namespace WantedExt.Biology.TuringBistableDispersionWanted

open Matrix MathlibExt.Biology.Dynamics.TuringCrossDiffusion
open MathlibExt.Biology.Dynamics.TuringPatterns (fourierMode)

/-- The Keller–Segel–Allee kinetics on `x = (u, v)`: Allee growth `u * (b - u) * (u - d)` of
the cells and production `u` and decay `a * v` of the chemoattractant. -/
def ksAlleeKinetics (a b d : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 * (b - x 0) * (x 0 - d), x 0 - a * x 1]

/-- The chemotactic sensitivity map `u ↦ c * u`: at cell density `b` its value `c * b` is the
linearized chemotaxis coefficient in `kellerSegelDiffusion 1 D c b`. -/
def ksAlleeChemotaxis (c : ℝ) (u : ℝ) : ℝ :=
  c * u

/-- For `a ≠ 0`, the Jacobian `J = [[-b * (b - d), 0], [1, -a]]` of the Keller–Segel–Allee
kinetics `ksAlleeKinetics a b d` at the homogeneous steady state `(b, b / a)`
(`turing_bistable_dispersion` states the derivative identities). -/
def ksAlleeJacobian (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-b * (b - d), 0; 1, -a]

/-- The mode matrix `J - ρ * D` of the Keller–Segel–Allee linearization on the Laplacian
eigenmode of eigenvalue `ρ`, with `J = ksAlleeJacobian a b d` and the Keller–Segel diffusion
matrix `D = [[1, -c * b], [0, D]]` at cell density `b`. -/
def ksAlleeModeMatrix (a b c d D ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ksAlleeJacobian a b d - ρ • kellerSegelDiffusion 1 D c b

/-- The displayed trace `T = -b * (b - d) - a - ρ * (1 + D)` of the Keller–Segel–Allee mode
matrix. -/
def ksAlleeTrace (a b d D ρ : ℝ) : ℝ :=
  -b * (b - d) - a - ρ * (1 + D)

/-- The displayed determinant `Q = D * ρ ^ 2 - ρ * (c * b - a - D * b * (b - d)) + a * b * (b - d)`
of the Keller–Segel–Allee mode matrix. -/
def ksAlleeDet (a b c d D ρ : ℝ) : ℝ :=
  D * ρ ^ 2 - ρ * (c * b - a - D * b * (b - d)) + a * b * (b - d)

/-- The displayed Keller–Segel–Allee growth rate `λ = (T + √(T ^ 2 - 4 * Q)) / 2`, a root of
`λ ^ 2 - T * λ + Q = 0` with maximal real part (using the principal complex square root; ties
are possible). -/
noncomputable def ksAlleeGrowth (T Q : ℝ) : ℂ :=
  ((T : ℂ) + Complex.sqrt ((T ^ 2 - 4 * Q : ℝ) : ℂ)) / (2 : ℂ)

/-- The biharmonic kinetics `a * u * (c - u) * (u - b)`. -/
def biharmonicKinetics (a b c : ℝ) (u : ℝ) : ℝ :=
  a * u * (c - u) * (u - b)

/-- The displayed biharmonic growth rate `λ = D * ρ - ρ ^ 2 + a * c * (b - c)`, the eigenvalue
of the scalar linearized symbol on the Laplacian eigenmode of eigenvalue `ρ`. -/
def biharmonicGrowth (a b c D ρ : ℝ) : ℝ :=
  D * ρ - ρ ^ 2 + a * c * (b - c)

/-- When `D ^ 2 ≥ 4 * a * c * (c - b)`, the lower real root
`(D - √(D ^ 2 - 4 * a * c * (c - b))) / 2` of `ρ ^ 2 - D * ρ + a * c * (c - b) = 0`.
When `D ^ 2 < 4 * a * c * (c - b)`, there is no real root: the real square root used in the
definition returns zero, and the expression is `D / 2`. -/
noncomputable def biharmonicRootLo (a b c D : ℝ) : ℝ :=
  (D - Real.sqrt (D ^ 2 - 4 * a * c * (c - b))) / 2

/-- When `D ^ 2 ≥ 4 * a * c * (c - b)`, the upper real root
`(D + √(D ^ 2 - 4 * a * c * (c - b))) / 2` of `ρ ^ 2 - D * ρ + a * c * (c - b) = 0`.
When `D ^ 2 < 4 * a * c * (c - b)`, there is no real root: the real square root used in the
definition returns zero, and the expression is `D / 2`. -/
noncomputable def biharmonicRootHi (a b c D : ℝ) : ℝ :=
  (D + Real.sqrt (D ^ 2 - 4 * a * c * (c - b))) / 2

/-- A homogeneous equilibrium with complex mode growth rates `gr` (with `gr 0` the homogeneous
mode) is **Turing unstable**: the homogeneous mode is stable and some heterogeneous mode
grows. -/
def IsTuringUnstable (gr : ℕ → ℂ) : Prop :=
  (gr 0).re < 0 ∧ ∃ j, j ≠ 0 ∧ 0 < (gr j).re

/-- **Dispersion relations of the bistable Turing examples.** Let `ρ 0 = 0` and `0 < ρ j` for
`j ≠ 0`. The eigenvalues of `-∇²` on `Ω = [0, L] ^ N` (`N = 1, 2`) with periodic boundary
conditions are an example; no order of the `ρ j` is assumed.

For the Keller–Segel system with Allee growth, with `a, c, D > 0` and `b > d > 0`, the kinetics
`ksAlleeKinetics a b d` vanish at the origin, where their Jacobian `[[-b * d, 0], [1, -a]]` is
triangular with both diagonal entries negative, and at `(b, b / a)`, where the entries of
`ksAlleeJacobian a b d` are their partial derivatives; the off-diagonal chemotaxis entry of
`kellerSegelDiffusion 1 D c b` is the negative of the value of `ksAlleeChemotaxis c` at `b`. The
mode matrix at `ρ j` is `crossModeMatrix` at the wavenumber `k = √(ρ j)`; it has the displayed
trace `T` and determinant `Q`, and the displayed `λ = (T + √(T ^ 2 - 4 * Q)) / 2` is an
eigenvalue of it with maximal real part. For some eigenvector `v ≠ 0` of `λ`, the Fourier mode
`exp (λ * t) * cos (k * x) • v` solves the system linearized at `(b, b / a)`, in one space
variable `x`, so `λ` is the growth rate of the mode. The homogeneous mode is stable, and for
suitable parameters the equilibrium is Turing unstable.

For the biharmonic model, with `a, D > 0` and `c > b > 0`, `biharmonicKinetics a b c` vanishes
at `0`, with derivative `-a * b * c < 0`, and at `u₀ = c`, with derivative `a * c * (b - c)`.
Let `A` be a linear map, such as the Laplacian, and `w ≠ 0` an eigenvector with `A w = -r • w`.
Then `A (A w) = r ^ 2 • w`, so the linearized operator `-D • A - A ^ 2 + (a * c * (b - c)) • 1`
multiplies `w` by the displayed `λ = D * r - r ^ 2 + a * c * (b - c)` (the growth rate). The
homogeneous state `u₀ = c` is stable, and it is Turing unstable exactly when some `ρ j` with
`j ≠ 0` lies strictly between the roots of `ρ ^ 2 - D * ρ + a * c * (c - b) = 0`, which requires
`D ^ 2 > 4 * a * c * (c - b)`.

The kinetics are bistable in these parameter regimes (`u = 0` and `u = b`, respectively
`u = c`, stable); the source's finite-time simulations are a numerical observation, not part
of this statement.

Source: A. L. Krause, E. A. Gaffney, T. J. Jewell et al., "Turing instabilities are not enough
to ensure pattern formation", Bulletin of Mathematical Biology 86 (2024),
https://doi.org/10.1007/s11538-023-01250-4. Section 2, equations (1) and (4)–(7). -/
theorem_wanted turing_bistable_dispersion :
    (∀ (ρ : ℕ → ℝ), ρ 0 = 0 → (∀ j, j ≠ 0 → 0 < ρ j) →
      (∀ (a b c d D : ℝ), 0 < a → 0 < c → 0 < D → 0 < d → d < b →
        ksAlleeKinetics a b d ![0, 0] = 0 ∧
        MetaMathlibExt.jacobianMatrix (ksAlleeKinetics a b d) ![0, 0] = !![-b * d, 0; 1, -a] ∧
        -b * d < 0 ∧ -a < 0 ∧
        ksAlleeKinetics a b d ![b, b / a] = 0 ∧
        deriv (fun u => (ksAlleeKinetics a b d ![u, b / a]) 0) b = -b * (b - d) ∧
        deriv (fun v => (ksAlleeKinetics a b d ![b, v]) 0) (b / a) = 0 ∧
        deriv (fun u => (ksAlleeKinetics a b d ![u, b / a]) 1) b = 1 ∧
        deriv (fun v => (ksAlleeKinetics a b d ![b, v]) 1) (b / a) = -a ∧
        ksAlleeJacobian a b d 0 0 =
          deriv (fun u => (ksAlleeKinetics a b d ![u, b / a]) 0) b ∧
        ksAlleeJacobian a b d 0 1 =
          deriv (fun v => (ksAlleeKinetics a b d ![b, v]) 0) (b / a) ∧
        ksAlleeJacobian a b d 1 0 =
          deriv (fun u => (ksAlleeKinetics a b d ![u, b / a]) 1) b ∧
        ksAlleeJacobian a b d 1 1 =
          deriv (fun v => (ksAlleeKinetics a b d ![b, v]) 1) (b / a) ∧
        deriv (ksAlleeChemotaxis c) b = c ∧
        kellerSegelDiffusion 1 D c b 0 1 = -(ksAlleeChemotaxis c b) ∧
        (∀ j, ksAlleeModeMatrix a b c d D (ρ j) =
          crossModeMatrix (ksAlleeJacobian a b d) (kellerSegelDiffusion 1 D c b)
            (Real.sqrt (ρ j))) ∧
        (∀ j, (ksAlleeModeMatrix a b c d D (ρ j)).trace = ksAlleeTrace a b d D (ρ j)) ∧
        (∀ j, (ksAlleeModeMatrix a b c d D (ρ j)).det = ksAlleeDet a b c d D (ρ j)) ∧
        (∀ j, ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
          (ksAlleeModeMatrix a b c d D (ρ j)).map (↑) *ᵥ v =
            ksAlleeGrowth (ksAlleeTrace a b d D (ρ j)) (ksAlleeDet a b c d D (ρ j)) • v ∧
          IsCrossLinearizedSolution (ksAlleeJacobian a b d) (kellerSegelDiffusion 1 D c b)
            (fourierMode
              (ksAlleeGrowth (ksAlleeTrace a b d D (ρ j)) (ksAlleeDet a b c d D (ρ j)))
              (Real.sqrt (ρ j)) v) ∧
          ∀ μ : ℂ, ∀ w : Fin 2 → ℂ, w ≠ 0 →
            (ksAlleeModeMatrix a b c d D (ρ j)).map (↑) *ᵥ w = μ • w →
            μ.re ≤ (ksAlleeGrowth (ksAlleeTrace a b d D (ρ j))
              (ksAlleeDet a b c d D (ρ j))).re) ∧
        (ksAlleeGrowth (ksAlleeTrace a b d D (ρ 0))
          (ksAlleeDet a b c d D (ρ 0))).re < 0) ∧
      (∃ (a b c d D : ℝ), 0 < a ∧ 0 < c ∧ 0 < D ∧ 0 < d ∧ d < b ∧
        IsTuringUnstable (fun j => ksAlleeGrowth (ksAlleeTrace a b d D (ρ j))
          (ksAlleeDet a b c d D (ρ j))))) ∧
    (∀ (ρ : ℕ → ℝ), ρ 0 = 0 → (∀ j, j ≠ 0 → 0 < ρ j) →
      (∀ (a b c D : ℝ), 0 < a → 0 < D → 0 < b → b < c →
        biharmonicKinetics a b c 0 = 0 ∧
        deriv (biharmonicKinetics a b c) 0 = -a * b * c ∧
        -a * b * c < 0 ∧
        biharmonicKinetics a b c c = 0 ∧
        deriv (biharmonicKinetics a b c) c = a * c * (b - c) ∧
        (∀ (V : Type*) [AddCommGroup V] [Module ℝ V] (A : V →ₗ[ℝ] V) (w : V) (r : ℝ),
          w ≠ 0 → A w = -r • w →
            -D • A w - A (A w) + deriv (biharmonicKinetics a b c) c • w =
              biharmonicGrowth a b c D r • w) ∧
        (∀ r, -D * (-r) - r ^ 2 + deriv (biharmonicKinetics a b c) c =
          biharmonicGrowth a b c D r) ∧
        biharmonicGrowth a b c D (ρ 0) < 0 ∧
        (IsTuringUnstable (fun j => (biharmonicGrowth a b c D (ρ j) : ℂ)) ↔
          ∃ j, j ≠ 0 ∧ biharmonicRootLo a b c D < ρ j ∧
            ρ j < biharmonicRootHi a b c D) ∧
        ((∃ j, j ≠ 0 ∧ biharmonicRootLo a b c D < ρ j ∧
            ρ j < biharmonicRootHi a b c D) →
          4 * a * c * (c - b) < D ^ 2)) ∧
      (∃ (a b c D : ℝ), 0 < a ∧ 0 < D ∧ 0 < b ∧ b < c ∧
        IsTuringUnstable (fun j => (biharmonicGrowth a b c D (ρ j) : ℂ))))

end WantedExt.Biology.TuringBistableDispersionWanted
