/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import MathlibExt.Geometry.InfiniteTransversalsSpannedHyperplanes

namespace MathlibExt.Geometry

open InfiniteTransversalsSpannedHyperplanesWanted

/-- **Beck's dichotomy for affine hyperplanes.** For each integer $d \ge 2$ one can choose
$\beta, \gamma \in (0,1)$ and a natural number $N$ depending only on $d$. For a finite set
$S \subseteq \mathbb{R}^d$ of size $n \ge N$, suppose that $|S \cap H| < \beta n$ for every
affine hyperplane $H$ (a level set of a nonzero linear functional). Then at least $\gamma n^d$
distinct affine hyperplanes occur as affine spans of subsets of $S$.

Source: Beck's theorem as stated in [Thao Do, *Extending Erdős–Beck's theorem to higher
dimensions* (§1, size convention before Definition 1.3 and Theorem 1.5, p. 2)][do2018extending]. -/
public theorem_wanted beck_hyperplane_dichotomy :
    ∀ d : ℕ, 2 ≤ d → ∃ β γ : ℝ, β ∈ Set.Ioo 0 1 ∧ γ ∈ Set.Ioo 0 1 ∧
      ∃ N : ℕ, ∀ S : Finset (Fin d → ℝ), N ≤ S.card →
        (∀ H : AffineSubspace ℝ (Fin d → ℝ), ITSP.IsAffineHyperplane d H →
          (((S : Set (Fin d → ℝ)) ∩ H).ncard : ℝ) < β * S.card) →
        γ * (S.card : ℝ) ^ d ≤ ((ITSP.SpannedHyperplaneSet d S).ncard : ℝ)

end MathlibExt.Geometry
