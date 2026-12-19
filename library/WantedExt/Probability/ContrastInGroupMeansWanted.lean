/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.CochranIndependence

/-! # Contrasts in group means -/

open scoped BigOperators

namespace WantedExt.Probability.ContrastInGroupMeansWanted

/-- **Contrasts in group means.** Let $g \ge 1$. A *contrast* in treatment means or effects
$\mu_1, \dots, \mu_g$ is a linear combination $w(\{\mu_i\}) = \sum_{i=1}^g w_i \mu_i$ whose
coefficients $w = (w_1, \dots, w_g) \in \mathbb{R}^g$ satisfy $\sum_{i=1}^g w_i = 0$; the
coefficient vector $w$ is also called a contrast. In a one-way layout in which group $i$ has
$n_i \ge 1$ responses $y_{i1}, \dots, y_{in_i}$, with group means
$\bar y_{i\bullet} = \frac{1}{n_i}\sum_{j=1}^{n_i} y_{ij}$, the contrast $w$ in the observed
group means is $w(\{\bar y_{i\bullet}\}) = \sum_{i=1}^g w_i \bar y_{i\bullet}$.

Source: G. W. Oehlert, *A First Course in Design and Analysis of Experiments*, W. H. Freeman,
2000, §4.1, p. 66 (read in the author's 2010 PDF, whose page numbers are used),
https://users.stat.umn.edu/~gary/book/fcdae.pdf#page=86. -/
public def_wanted contrastInGroupMeans {g : ℕ} (hg : 1 ≤ g)
    {ι : Type*} [Fintype ι] (grp : ι → Fin g) (hne : ∀ i : Fin g, ∃ j, grp j = i) :
    {F : ({w : Fin g → ℝ // ∑ i, w i = 0} → (Fin g → ℝ) → ℝ) //
      (∀ w μ, F w μ = ∑ i, w.1 i * μ i) ∧
      ∀ w x, F w (fun i => ProbabilityTheory.groupMean grp x i)
        = ∑ i, w.1 i * ProbabilityTheory.groupMean grp x i}

end WantedExt.Probability.ContrastInGroupMeansWanted
