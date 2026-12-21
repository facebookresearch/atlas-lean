/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Physlib.Mathematics.Modules.CrossProductMatrix

/-! # Rodrigues' formula and exponential coordinates of rotations -/

namespace WantedExt.Physics

open Matrix
open scoped Matrix

/-- **Rodrigues' formula and exponential coordinates of rotations.** For a unit vector $u \in
\mathbb R^3$, write $[u]$ for the matrix of $x \mapsto u \times x$. For every real $\theta$ the
matrix exponential $R = \exp(\theta[u])$ equals $I + \sin \theta [u] + (1 - \cos \theta)[u]^2$.
It belongs to $\mathrm{SO}(3)$, fixes $u$ and sends every $x$ perpendicular to $u$ to $\cos
\theta \, x + \sin \theta \, (u \times x)$.

Every $R \in \mathrm{SO}(3)$ has such a representation with $0 \le \theta \le \pi$. Every such
representation satisfies $\operatorname{tr}(R) = 1 + 2 \cos \theta$. If $R \ne I$ and
$\operatorname{tr}(R) \ne -1$, the pair $(u, \theta)$ in this range is unique and $[u] = (R -
R^\top)/(2 \sin \theta)$.

Source: [K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*
(§3.2.3, exponential coordinates of rotation)][lynch2017modernrobotics].
In the authors' large-print preprint of the updated first edition
([30 December 2019](https://hades.mech.northwestern.edu/images/2/2e/MR-largefont-v2.pdf)),
see Proposition 3.11 and Eq. (3.51) on p. 82, Eq. (3.54) on p. 84 and case (c) of the rotation
logarithm algorithm, Eq. (3.61) on p. 86.
The source describes the action geometrically. It does not separately prove the two vector
identities or phrase uniqueness in terms of the axis and angle as a pair. -/
public theorem_wanted rodrigues_formula_and_exponential_coordinates :
    let expRotation (u : Fin 3 → ℝ) (θ : ℝ) :=
      NormedSpace.exp (θ • crossProductMatrix u)
    let represents (R : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 3 → ℝ) (θ : ℝ) :=
      dotProduct u u = 1 ∧ θ ∈ Set.Icc 0 Real.pi ∧ R = expRotation u θ
    (∀ (u : Fin 3 → ℝ) (θ : ℝ), dotProduct u u = 1 →
      let W := crossProductMatrix u
      let R := expRotation u θ
      R = 1 + Real.sin θ • W + (1 - Real.cos θ) • (W ^ 2) ∧
      R ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ R *ᵥ u = u ∧
      (∀ x : Fin 3 → ℝ, dotProduct u x = 0 →
        R *ᵥ x = Real.cos θ • x + Real.sin θ • (u ⨯₃ x))) ∧
    ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ specialOrthogonalGroup (Fin 3) ℝ →
      (∃ u θ, represents R u θ) ∧
      ∀ u θ, represents R u θ →
        R.trace = 1 + 2 * Real.cos θ ∧
        (R ≠ 1 → R.trace ≠ -1 →
          crossProductMatrix u = (2 * Real.sin θ)⁻¹ • (R - Rᵀ) ∧
          ∀ u' θ', represents R u' θ' → u' = u ∧ θ' = θ)

end WantedExt.Physics
