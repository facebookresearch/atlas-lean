/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace MathlibExt.Analysis.ODE

/-- **Stability under complexification.** Let $A$ be a real $n\times n$ matrix, with $n\ge 0$,
let $C$ denote the same matrix over $\mathbb C$, and use the Euclidean operator norms. Then
$\|C\|=\|A\|$, $\|e^{tC}\|=\|e^{tA}\|$ for every real $t$, and $\|C^k\|=\|A^k\|$ for every
nonnegative integer $k$.

In continuous time the following are equivalent: all real solutions of $x'=Ax$ tend to zero;
all complex solutions of $z'=Cz$ tend to zero; there exist $c,\lambda>0$ such that
$\|e^{tA}\|\le c e^{-\lambda t}$ for all $t\ge 0$; and every eigenvalue of $C$ lies in the
open left half-plane. Solutions are taken on $[0,\infty)$ with a right derivative at zero.

In discrete time the following are equivalent: all real solutions of $x_{k+1}=Ax_k$ tend to
zero; all complex solutions of $z_{k+1}=Cz_k$ tend to zero; there exist $c>0$ and $\rho<1$
such that $\|A^k\|\le c\rho^k$ for all $k\in\mathbb N$; and every eigenvalue of $C$ lies in
the open unit disk.

For a nonreal eigenvalue $\mu$ of $C$ with eigenvector $v$, $\overline\mu$ is also an eigenvalue.
The real and imaginary parts of $e^{t\mu}v$ give real solutions in continuous time, and those
of $\mu^k v$ give real solutions in discrete time.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Texts in Applied Mathematics 6, Springer, 1998, Appendix C.4, p. 487 (realification),
§5.5, Proposition 5.5.5, pp. 212–213; see also Appendix A.1, (A.1), p. 447 (operator norms),
and Appendix C.5, Proposition C.5.1 and its proof, pp. 491–492 (spectral tests and eigenmodes).
[Author's copy](https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf).
The source does not prove the bounds $\|e^{tA}\|\le c e^{-\lambda t}$ and $\|A^k\|\le c\rho^k$ or
their equivalence with the other conditions, nor that $\overline\mu$ is an eigenvalue. -/
public theorem_wanted real_complex_stability {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    let C := A.map Complex.ofReal
    let ode {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin n) (Fin n) 𝕜)
        (x : ℝ → EuclideanSpace 𝕜 (Fin n)) :=
      ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (M.toEuclideanLin (x t)) (Set.Ici 0) t
    let recurrence {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin n) (Fin n) 𝕜)
        (x : ℕ → EuclideanSpace 𝕜 (Fin n)) := ∀ k, x (k + 1) = M.toEuclideanLin (x k)
    ‖C‖ = ‖A‖ ∧
      (∀ t : ℝ, ‖NormedSpace.exp (t • C)‖ = ‖NormedSpace.exp (t • A)‖) ∧
      (∀ k : ℕ, ‖C ^ k‖ = ‖A ^ k‖) ∧
      List.TFAE [∀ x, ode A x → Tendsto x atTop (𝓝 0),
        ∀ z, ode C z → Tendsto z atTop (𝓝 0),
        ∃ c rate : ℝ, 0 < c ∧ 0 < rate ∧ ∀ t ≥ 0,
          ‖NormedSpace.exp (t • A)‖ ≤ c * Real.exp (-rate * t),
        ∀ μ : ℂ, Module.End.HasEigenvalue C.toEuclideanLin μ → μ.re < 0] ∧
      List.TFAE [∀ x, recurrence A x → Tendsto x atTop (𝓝 0),
        ∀ z, recurrence C z → Tendsto z atTop (𝓝 0),
        ∃ c ρ : ℝ, 0 < c ∧ ρ < 1 ∧ ∀ k : ℕ, ‖A ^ k‖ ≤ c * ρ ^ k,
        ∀ μ : ℂ, Module.End.HasEigenvalue C.toEuclideanLin μ → ‖μ‖ < 1] ∧
      ∀ (μ : ℂ) (v : EuclideanSpace ℂ (Fin n)), μ.im ≠ 0 →
        Module.End.HasEigenvector C.toEuclideanLin μ v →
        Module.End.HasEigenvalue C.toEuclideanLin (star μ) ∧
          ∀ p ∈ ({Complex.re, Complex.im} : Set (ℂ → ℝ)),
            let part (w : ℂ) := WithLp.toLp 2 (fun i => p (w * v i))
            ode A (fun t => part (Complex.exp (t * μ))) ∧ recurrence A (fun k => part (μ ^ k))

end MathlibExt.Analysis.ODE
