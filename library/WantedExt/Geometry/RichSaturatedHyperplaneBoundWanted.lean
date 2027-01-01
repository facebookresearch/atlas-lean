/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.HyperplaneSaturation

namespace WantedExt.Geometry.RichSaturatedHyperplaneBoundWanted

open MathlibExt.Geometry MathlibExt.Geometry.InfiniteTransversalsSpannedHyperplanesWanted

/-- **Spanned hyperplanes from a rich saturated hyperplane.** For each dimension $d \ge 2$
there is a threshold $N$ depending only on $d$. For any $a,b>0$ there is a constant
$c=c(d,a,b)>0$ with the following property. Let $S \subseteq \mathbb{R}^d$ be finite with
$n=|S| \ge N$, and let $H$ be an affine hyperplane with $|S \cap H| \ge bn$. Suppose the
nonempty subsets of $S \cap H$ span at least $a|S \cap H|^{d-1}$ distinct flats of dimension
$d-2$. Then at least $c |S \setminus H| n^{d-1}$ distinct affine hyperplanes are affine spans
of subsets of $S$. The lower bound is zero when $S \subseteq H$.

Source: Thao Do, *Extending Erdős–Beck's theorem to higher dimensions*, Computational Geometry
90 (2020), article 101625, doi:10.1016/j.comgeo.2020.101625; locators as in arXiv:1607.00048v4:
Theorem 1.4, p. 2. -/
public theorem_wanted rich_saturated_hyperplane_bound :
    ∀ d : ℕ, 2 ≤ d → ∃ N : ℕ, ∀ a b : ℝ, 0 < a → 0 < b → ∃ c : ℝ, 0 < c ∧
      ∀ S : Set (Fin d → ℝ), S.Finite → N ≤ S.ncard →
        ∀ H : AffineSubspace ℝ (Fin d → ℝ), ITSP.IsAffineHyperplane d H →
          b * (S.ncard : ℝ) ≤ ((S ∩ H).ncard : ℝ) → IsSaturatedHyperplane S H a →
          c * ((S \ H).ncard : ℝ) * (S.ncard : ℝ) ^ (d - 1) ≤
            ((ITSP.SpannedHyperplaneSet d S).ncard : ℝ)

end WantedExt.Geometry.RichSaturatedHyperplaneBoundWanted
