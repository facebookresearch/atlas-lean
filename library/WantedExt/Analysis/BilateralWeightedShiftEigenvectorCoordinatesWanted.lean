/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
public import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

@[expose] public section

namespace WantedExt.Analysis.BilateralWeightedShiftEigenvectorCoordinatesWanted

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
open scoped BigOperators _root_.lp

/-- **Eigenvector coordinates of a bilateral weighted shift.** Let $(w_j)_{j\in\mathbb Z}$
be a bounded sequence of strictly positive real numbers, and let $T$ be the operator on
$\ell^2(\mathbb Z;\mathbb C)$ given by $(Tx)_{j+1}=w_j x_j$. If $x\ne 0$ and
$Tx=\lambda x$ with $\lambda\in\mathbb C\setminus\{0\}$, then
$\lambda x_{j+1}=w_j x_j$ for every $j\in\mathbb Z$. For each integer $n\ge 1$, put
$P_n=\prod_{j=0}^{n-1}w_j$ and $Q_n=\prod_{j=-n}^{-1}w_j$. Then
$x_n=(P_n/\lambda^n)x_0$ and $x_{-n}=(\lambda^n/Q_n)x_0$.

Source: Emma D’Aniello and Martina Maiuriello, *On the spectrum of weighted shifts*,
arXiv:2210.01510v1 (2022), proof of Proposition 3.2.1(1), Case 1.A, p. 15. -/
theorem_wanted bilateralWeightedShift_eigenvector_coordinates
    (w : ℤ → ℝ) (hpos : ∀ j, 0 < w j)
    (hbdd : ∃ C : ℝ, ∀ j, ‖(w j : ℂ)‖ ≤ C)
    (x : ℓ²(ℤ, ℂ)) (μ : ℂ) (hμ : μ ≠ 0)
    (heig : Module.End.HasEigenvector
      ((bilateralShiftCLM (𝕜 := ℂ)).comp
        (diagonalCLM (fun j : ℤ => (w j : ℂ)) hbdd)).toLinearMap μ x) :
    (∀ j : ℤ, μ * x (j + 1) = (w j : ℂ) * x j) ∧
      ∀ n : ℕ, 1 ≤ n →
        let P : ℝ := ∏ k ∈ Finset.range n, w (k : ℤ)
        let Q : ℝ := ∏ k ∈ Finset.range n, w ((k : ℤ) - (n : ℤ))
        x (n : ℤ) = ((P : ℂ) / μ ^ n) * x 0 ∧
          x (-(n : ℤ)) = (μ ^ n / (Q : ℂ)) * x 0

end WantedExt.Analysis.BilateralWeightedShiftEigenvectorCoordinatesWanted
