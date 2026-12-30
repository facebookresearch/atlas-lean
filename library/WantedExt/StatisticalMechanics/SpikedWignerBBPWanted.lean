/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.WignerMatrixReal

/-!
# The BBP transition for the rank-one spiked Wigner model

The noise matrices are the normalised real Wigner matrices `wignerMatrixReal Z N` of
`MathlibExt.Probability.WignerMatrixReal`, built from one upper-triangular array `Z` of
independent Gaussian variables, so that the matrices of all sizes live on one probability space
and the almost-sure limits refer to this coupling.
-/

public section

set_option autoImplicit false

namespace WantedExt.StatisticalMechanics.SpikedWignerBBP

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open MathlibExt.Probability.WignerMatrixMomentsWanted (wignerMatrixReal)

/-- **The BBP phase transition for the rank-one spiked Wigner model.** Let $(\Omega, P)$ be a
probability space and let $Z_{ij}$, $0 \le i \le j$, be independent real random variables with
$Z_{ij} \sim \mathcal N(0, 1)$ for $i < j$ and $Z_{ii} \sim \mathcal N(0, 2)$. For $N \ge 1$ let
$W_N$ be the $N \times N$ symmetric matrix with entries $Z_{\min(i,j)\max(i,j)}/\sqrt N$, a
$\mathrm{GOE}(N)$ matrix with off-diagonal variance $1/N$ and diagonal variance $2/N$. Let
$x_N$ be a random vector in $\mathbb R^N$, that is, a measurable map $\Omega \to \mathbb R^N$,
independent of $W_N$, and suppose that $\|x_N\|_2^2 / N \to 1$ almost surely. For $\lambda \ge 0$
let

$$Y_N = \frac{\sqrt\lambda}{N}\, x_N x_N^\top + W_N,$$

let $\lambda_1(Y_N) \ge \lambda_2(Y_N) \ge \dots \ge \lambda_N(Y_N)$ be its eigenvalues,
counted with multiplicity, and for $N \ge 2$ let $\hat v_N$ be any unit eigenvector of $Y_N$
for $\lambda_1(Y_N)$, with $u_N = x_N / \|x_N\|_2$. Then, as $N \to \infty$, almost surely:

1. if $\lambda \le 1$, then $\lambda_1(Y_N) \to 2$ and $\langle \hat v_N, u_N \rangle^2 \to 0$;
2. if $\lambda > 1$, then $\lambda_1(Y_N) \to \sqrt\lambda + 1/\sqrt\lambda$,
   $\langle \hat v_N, u_N \rangle^2 \to 1 - 1/\lambda$ and $\lambda_2(Y_N) \to 2$.

In the formal statement, the eigenvalues are the roots of the characteristic polynomial of
$Y_N$ sorted in decreasing order, which for the symmetric matrix $Y_N$ are Mathlib's
`Matrix.IsHermitian.eigenvalues₀` (`Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀`).
Vectors are functions `Fin N → ℝ`, with $\langle a, b \rangle = a \cdot b$ and
$\langle \hat v_N, u_N \rangle^2 = (\hat v_N \cdot x_N)^2 / (x_N \cdot x_N)$. The eigenvector
conclusions hold for every choice of the unit eigenvectors $\hat v_N$.

Source: as stated on the repository page [Spiked Wigner model and the BBP spectral phase transition](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/StatisticalMechanics/spin-glasses/amp-and-bayes-optimal-inference/spiked-wigner-model-and-bbp-spectral-transition.md),
which credits [D. Féral and S. Péché, *The Largest Eigenvalue of Rank One Deformation of Large
Wigner Matrices* (Theorem 1.1)][feral2007largest] (not read; unverified) and
[F. Benaych-Georges and R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
perturbations of large random matrices* (Theorems 2.1 and 2.3)][benaychgeorges2011eigenvalues]
(not read; unverified). -/
theorem_wanted spikedWigner_bbp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → ℕ → Ω → ℝ)
    (hZ : iIndepFun (fun p : {p : ℕ × ℕ // p.1 ≤ p.2} => Z p.1.1 p.1.2) P)
    (hZoff : ∀ i j, i < j → P.map (Z i j) = gaussianReal 0 1)
    (hZdiag : ∀ i, P.map (Z i i) = gaussianReal 0 2)
    (x : (N : ℕ) → Ω → Fin N → ℝ) (hxm : ∀ N, Measurable (x N))
    (hx : ∀ N, IndepFun (x N)
      (fun ω (p : {p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.2 < N}) => Z p.1.1 p.1.2 ω) P)
    (hxnorm : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ => x N ω ⬝ᵥ x N ω / N) atTop (𝓝 1))
    (lam : ℝ) (hlam : 0 ≤ lam) :
    let Y : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ := fun N ω =>
      (Real.sqrt lam / N) • vecMulVec (x N ω) (x N ω) + wignerMatrixReal Z N ω
    let eig : (N : ℕ) → Ω → ℕ → ℝ := fun N ω k =>
      ((Y N ω).charpoly.roots.sort (· ≥ ·)).getD k 0
    ∀ v : (N : ℕ) → Ω → Fin N → ℝ,
      (∀ N, 2 ≤ N → ∀ ω, v N ω ⬝ᵥ v N ω = 1 ∧ Y N ω *ᵥ v N ω = eig N ω 0 • v N ω) →
      let overlap : ℕ → Ω → ℝ := fun N ω => (v N ω ⬝ᵥ x N ω) ^ 2 / (x N ω ⬝ᵥ x N ω)
      (lam ≤ 1 → ∀ᵐ ω ∂P, Tendsto (fun N => eig N ω 0) atTop (𝓝 2) ∧
        Tendsto (fun N => overlap N ω) atTop (𝓝 0)) ∧
      (1 < lam → ∀ᵐ ω ∂P,
        Tendsto (fun N => eig N ω 0) atTop (𝓝 (Real.sqrt lam + 1 / Real.sqrt lam)) ∧
        Tendsto (fun N => overlap N ω) atTop (𝓝 (1 - 1 / lam)) ∧
        Tendsto (fun N => eig N ω 1) atTop (𝓝 2))

end WantedExt.StatisticalMechanics.SpikedWignerBBP
