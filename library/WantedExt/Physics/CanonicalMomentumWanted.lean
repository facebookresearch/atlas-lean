/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SobolevMorrey
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import WantedExt.NumberTheory.TwoNinetyTheoremWanted
public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Defs.Basic

/-!
# Canonical momentum for a position-dependent kinetic matrix

For $L(q,v) = \tfrac12 v^T G(q) v + A(q)^T v - V(q)$ with $G$ symmetric positive definite,
the velocity gradient is $p = G(q) v + A(q)$, and the energy $p^T v - L(q,v)$ is the
Hamiltonian $H(q,p) = \tfrac12 (p - A(q))^T G(q)^{-1} (p - A(q)) + V(q)$.
-/

@[expose] public section

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
open MathlibExt.NumberTheory.TwoNinetyTheoremWanted.NumberTheory.TwoNinety
open MathlibExt.Probability.FokkerPlanck
open scoped ContDiff Matrix

namespace WantedExt.Physics.CanonicalMomentumWanted

/-- **Canonical momentum for a position-dependent kinetic matrix.** Let $q$ range over an open
subset $U$ of $\mathbb{R}^n$ with $n \ge 1$. Let $G(q)$ be a smooth symmetric positive definite
real $n \times n$ matrix, $A(q)$ a smooth covector field written in column coordinates, and
$V(q)$ a smooth real potential. For the Lagrangian
$L(q,v) = \tfrac12 v^{\mathsf T} G(q) v + A(q)^{\mathsf T} v - V(q)$, the velocity gradient is
the canonical momentum $p = G(q) v + A(q)$; moreover $G(q)$ is invertible, and the energy
$p^{\mathsf T} v - L(q,v)$ is the Hamiltonian in momentum coordinates,
$H(q,p) = \tfrac12 (p - A(q))^{\mathsf T} G(q)^{-1} (p - A(q)) + V(q)$. When $A(q)=0$, the energy is
$H(q,p)=\tfrac12 p^{\mathsf T}G(q)^{-1}p+V(q)$ with $p=G(q)v$.

Sources: V. Ivrii, *Partial Differential Equations*, University of Toronto APM346, §10.5.1,
which states the formulas without derivation: Example 10.5.1, (10.5.11)-(10.5.12), p. 319,
and Example 10.5.2, (10.5.17)-(10.5.18), p. 320; (10.5.9) and (10.5.13) define $K$ and $L$
on pp. 318-319
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=329). -/
theorem_wanted canonicalMomentum_kineticMatrix
    {n : ℕ} (hn : 1 ≤ n)
    (U : Set (E n)) (hU : IsOpen U)
    (G : E n → Matrix (Fin n) (Fin n) ℝ)
    (A : E n → (Fin n → ℝ))
    (V : E n → ℝ)
    (hGdiff : ∀ i j, ContDiffOn ℝ ∞ (fun q => G q i j) U)
    (hAdiff : ContDiffOn ℝ ∞ A U)
    (hVdiff : ContDiffOn ℝ ∞ V U)
    (hGsymm : ∀ q ∈ U, (G q).IsSymm)
    (hGpos : ∀ q ∈ U, ∀ v : Fin n → ℝ, v ≠ 0 → 0 < evalQ (G q) v) :
    ∀ q ∈ U,
      IsUnit (G q) ∧
        (∀ v, grad (fun w => 1 / 2 * evalQ (G q) w + A q ⬝ᵥ w - V q) v
          = (G q) *ᵥ v + A q) ∧
        (∀ v, ((G q) *ᵥ v + A q) ⬝ᵥ v - (1 / 2 * evalQ (G q) v + A q ⬝ᵥ v - V q)
          = 1 / 2 * evalQ ((G q)⁻¹) ((G q) *ᵥ v + A q - A q) + V q) ∧
        (A q = 0 → ∀ v, (G q) *ᵥ v ⬝ᵥ v - (1 / 2 * evalQ (G q) v - V q)
          = 1 / 2 * evalQ ((G q)⁻¹) ((G q) *ᵥ v) + V q)

end WantedExt.Physics.CanonicalMomentumWanted
