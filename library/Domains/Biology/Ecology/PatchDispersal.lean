/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.NoisyPatchSelection
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix

/-!
# Dispersal and growth in a finite patch model

The dispersal term has zero total flux. The matrix acting on fluctuations in patch
proportions has zero column sums. On a single patch the growth functional of
`NoisyPatchModel` is the intrinsic rate minus half the noise variance.
-/

public section

open Matrix ProbabilityTheory Domains.Biology.Ecology.NoisyPatchSelection

namespace Domains.Biology.Ecology.PatchDispersal

variable {ι : Type*} [Fintype ι]

/-- **Dispersal conserves total abundance.** On a finite patch set, let $D$ be a real matrix
with zero row sums and nonnegative off-diagonal entries, where $D_{ij}$ for $i \ne j$ is the
rate from patch $i$ to patch $j$. For every real vector $x$ the net flux $D^\top x$ sums to
zero, including for the empty patch set. -/
theorem sum_dispersalFlux {D : Matrix ι ι ℝ} (hD : IsRateMatrix D) (x : ι → ℝ) :
    ∑ i, (Dᵀ *ᵥ x) i = 0 := by
  rw [← one_dotProduct, dotProduct_transpose_mulVec, hD.mulVec_one, dotProduct_zero]

/-- **Fluctuations of patch proportions.** For a real vector $y$ on a finite patch set,
the matrix acting on the patch fluctuations is $\operatorname{diag}(y)-yy^\top$.
The formula is defined even for weights outside the simplex. -/
@[expose] noncomputable def patchFluctuation [DecidableEq ι] (y : ι → ℝ) : Matrix ι ι ℝ :=
  diagonal y - vecMulVec y y

/-- **Column sums of the patch fluctuation matrix.** For real weights $y$ on a finite
patch set with $\sum_i y_i=1$, each column of $\operatorname{diag}(y)-yy^\top$ sums to zero.
The weights need not be positive. -/
theorem sum_patchFluctuation [DecidableEq ι] {y : ι → ℝ} (hy : ∑ i, y i = 1) (j : ι) :
    ∑ i, patchFluctuation y i j = 0 := by
  simp [patchFluctuation, diagonal_apply, vecMulVec, Finset.sum_sub_distrib, ← Finset.sum_mul, hy]

/-- **Growth functional on one patch.** Let $i$ be the only patch, with intrinsic rate
$\mu_i$ and noise matrix entry $\Sigma_{ii}$. For any real weights $y$ summing to one,
$y^\top(\mu-\Sigma y/2)=\mu_i-\Sigma_{ii}/2$. The rate, noise entry and competition
coefficient can be arbitrary reals. -/
theorem stochasticGrowthRate_single_patch [Subsingleton ι] (i : ι) (L : NoisyPatchModel ι)
    {y : ι → ℝ} (hy : ∑ j, y j = 1) :
    L.stochasticGrowthRate y = L.μ i - L.σ i i / 2 := by
  have sum_at (f : ι → ℝ) : ∑ j, f j = f i :=
    Fintype.sum_eq_single i fun j hj => (hj (Subsingleton.elim j i)).elim
  rw [sum_at] at hy
  simp [NoisyPatchModel.stochasticGrowthRate, mulVec, dotProduct, sum_at, hy, div_eq_mul_inv,
    mul_comm]

end Domains.Biology.Ecology.PatchDispersal
