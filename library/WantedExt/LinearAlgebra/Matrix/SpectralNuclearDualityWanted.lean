/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
public import MathlibExt.LinearAlgebra.Matrix.NearestSemiOrthogonalThinSVD

/-! # Duality of the spectral and nuclear norms -/

namespace Matrix

open MathlibExt.LinearAlgebra.Matrix.LowRankRecovery
open WantedExt.LinearAlgebra.NearestSemiOrthogonalWanted
open scoped Matrix.Norms.Frobenius

/-- **Duality of the spectral and nuclear norms.** Let $G$ be a real $m \times n$ matrix of
rank $r$ and put $k=\min(m,n)$. We retain $m,n\ge 1$ so the list of $k$ singular values is
nonempty, even though Lean extends it by zeros. The spectral norm is the largest singular
value and the nuclear norm is their sum. On the spectral unit ball the maximum of
$T \mapsto \operatorname{tr}(G^{\mathsf T}T)$ is the nuclear norm of $G$. Both the canonical
polar factor $P$ (the compact SVD product) and the product $UV^{\mathsf T}$ from any thin SVD
attain it, the latter using all $k$ columns, including those of zero weight.

On the spectral ball of radius $\rho\ge 0$, $-\rho P$ attains the minimum $-\rho\|G\|_*$.
At radius zero only zero is feasible. At positive radius the minimizer is unique exactly when
$r=k$. If $G=0$ every feasible matrix minimizes the pairing.

The roadmap derives the following refinement separately. For $\rho>0$, take matrices $U_0,V_0$
whose columns are orthonormal bases of the orthogonal complement of the column space of $G$
and of the kernel of $G$, respectively. The minimizers are exactly $-\rho S(Z)$, where
$S(Z)=P+U_0 Z V_0^{\mathsf T}$ and $Z$ ranges over the spectral unit ball of size
$(m-r)\times(n-r)$. For every $Z$ of this size, $\|S(Z)\|_F^2=r+\|Z\|_F^2$. Among the
minimizers, $-\rho P$ alone has least Frobenius norm.

Source: [J. Bernstein and L. Newhouse, *Old Optimizer, New Norm: An Anthology*
(Proposition 5, (18)–(19), Appendix B, (48)–(49), and
Table 1)][bernstein2024old] (not read; unverified).

Source: [T. Pethick, W. Xie, K. Antonakopoulos, Z. Zhu, A. Silveti-Falls and V. Cevher,
*Training Deep Learning Models with Norm-Constrained LMOs*
(equation (2) and Table 1)][pethick2025training] (not read; unverified). -/
public theorem_wanted spectral_norm_dual_nuclear_norm {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    let k := min m n
    let r := G.rank
    let P := G.polarFactor
    let pair := fun T : Matrix (Fin m) (Fin n) ℝ => trace (Gᵀ * T)
    let ball := fun ρ : ℝ => {T : Matrix (Fin m) (Fin n) ℝ | T.toEuclideanLin.singularValues 0 ≤ ρ}
    let attains := fun T => T ∈ ball 1 ∧ pair T = nuclearNorm G
    let minimizers := fun ρ => {T ∈ ball ρ | IsMinOn pair (ball ρ) T}
    IsGreatest (pair '' ball 1) (nuclearNorm G) ∧ attains P ∧
    (∀ (U : Matrix (Fin m) (Fin k) ℝ) (V : Matrix (Fin n) (Fin k) ℝ) (σ : Fin k → ℝ),
      IsThinSVD G U V σ → attains (U * Vᵀ)) ∧
    (∀ ρ : ℝ, 0 ≤ ρ → -ρ • P ∈ minimizers ρ ∧ pair (-ρ • P) = -ρ * nuclearNorm G ∧
      (G = 0 → minimizers ρ = ball ρ)) ∧
    ball 0 = {0} ∧ minimizers 0 = {0} ∧
    ∀ ρ : ℝ, 0 < ρ →
      (minimizers ρ = {-ρ • P} ↔ r = k) ∧
      (∀ T ∈ minimizers ρ, T ≠ -ρ • P → ‖-ρ • P‖ < ‖T‖) ∧
      ∀ (U₀ : Matrix (Fin m) (Fin (m - r)) ℝ) (V₀ : Matrix (Fin n) (Fin (n - r)) ℝ),
        U₀ᵀ * U₀ = 1 → V₀ᵀ * V₀ = 1 →
        U₀.toEuclideanLin.range = G.toEuclideanLin.rangeᗮ →
        V₀.toEuclideanLin.range = G.toEuclideanLin.ker →
        let S := fun Z : Matrix (Fin (m - r)) (Fin (n - r)) ℝ => P + U₀ * Z * V₀ᵀ
        minimizers ρ = (fun Z => -ρ • S Z) '' {Z | Z.toEuclideanLin.singularValues 0 ≤ 1} ∧
        ∀ Z, ‖S Z‖ ^ (2 : ℕ) = (r : ℝ) + ‖Z‖ ^ (2 : ℕ)

end Matrix
