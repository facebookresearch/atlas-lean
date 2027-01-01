/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
public import MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator

@[expose] public section

namespace WantedExt.Analysis.BilateralWeightedShiftPowerNormWanted

open MathlibExt.Analysis.InnerProductSpace.BilateralShiftOperator
open MathlibExt.Analysis.InnerProductSpace.LpDiagonalOperator
open scoped lp BigOperators

/-- **Power norms of a bilateral weighted shift.** Let $(w_j)_{j\in\mathbb Z}$ be a bounded
complex sequence. On $\ell^2(\mathbb Z;\mathbb C)$ let $T=S D_w$, where $D_w$ multiplies
coordinate $j$ by $w_j$ and $S$ shifts one place to the right. Then $T e_j=w_j e_{j+1}$
for every standard basis vector $e_j$. For every integer $m\ge 1$, the operator norm is
$\|T^m\|=\sup_{j\in\mathbb Z}\left|\prod_{k=0}^{m-1}w_{j+k}\right|$.

Source: Emma D’Aniello and Martina Maiuriello, *On the spectrum of weighted shifts*,
arXiv:2210.01510v1 (2022), Definition 2.2.1 and Remark 2.2.3(1), pp. 4–6. -/
theorem_wanted norm_bilateralWeightedShift_pow (w : ℤ → ℂ)
    (hw : ∃ C : ℝ, ∀ j : ℤ, ‖w j‖ ≤ C) :
    let T : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
      (bilateralShiftCLM (𝕜 := ℂ)).comp (diagonalCLM w hw)
    let e : ℤ → ℓ²(ℤ, ℂ) := fun j => lp.single (E := fun _ : ℤ => ℂ) 2 j 1
    (∀ j : ℤ, T (e j) = w j • e (j + 1)) ∧
      (∀ m : ℕ, 1 ≤ m →
        ‖T ^ m‖ = ⨆ j : ℤ, ‖∏ k ∈ Finset.range m, w (j + (k : ℤ))‖)

end WantedExt.Analysis.BilateralWeightedShiftPowerNormWanted
