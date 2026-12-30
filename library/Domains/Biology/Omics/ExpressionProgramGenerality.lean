/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ExpressionProgramHDP
public import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Entropy generality score of an expression program

## Main definitions

* `usageShare`: the distribution of an expression program's usage over the tissue groups.
* `generalityScore`: the Shannon entropy of that distribution.
-/

@[expose] public section

namespace Domains.Biology.Omics.ExpressionProgramGenerality

open scoped NNReal ENNReal

/-- **Usage shares of an expression program.** Let an expression program $k$ be used by tissue
groups $g = 1, \dots, G$ with total usages $u_{k1}, \dots, u_{kG} \ge 0$, not all zero, where the
usage of the program by a group is the aggregated weight that the group's samples put on the
program (in the three-level hierarchical Dirichlet process model of expression programs,
`Domains.Biology.Omics.IsExpressionProgramHDP`). Normalising the usages gives the distribution of
the program's usage over the groups,

$$q_{kg} = \frac{u_{kg}}{\sum_{h} u_{kh}}.$$

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/expression-programs-from-hierarchical-dirichlet-processes/`
`entropy-generality-score-of-an-expression-program.md`, which credits [G. K. Gerber,
R. D. Dowell, T. S. Jaakkola, D. K. Gifford, *Automated discovery of functional generality of
human gene expression programs* (Results, "The generality score naturally categorized programs
into a spectrum of responses to infection", and Protocol S1)][gerber2007generality] (not read;
unverified).
-/
noncomputable def usageShare {G : ℕ} (u : {u : Fin G → ℝ≥0 // u ≠ 0}) : PMF (Fin G) :=
  PMF.normalize (fun g => (u.1 g : ℝ≥0∞))
    (by
      rw [tsum_fintype]
      intro h
      exact u.2 (funext fun g => by
        exact_mod_cast (Finset.sum_eq_zero_iff.mp h) g (Finset.mem_univ g)))
    (by
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun g _ => ENNReal.coe_ne_top)

/-- **Generality score of an expression program.** For an expression program $k$ used by tissue
groups $g = 1, \dots, G$ with usages $u_{kg} \ge 0$, not all zero, and usage distribution
$q_{kg} = u_{kg} / \sum_h u_{kh}$, the generality score of the program is the Shannon entropy of
its usage distribution,

$$\mathcal G_k = -\sum_{g=1}^{G} q_{kg} \log q_{kg},$$

with $0 \log 0$ read as $0$: main's Shannon entropy `InformationTheory.shannonEntropy` of $q_k$.

Reading the page's $\log$ as $\log_2$, as in main's Shannon entropy, is introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/bioinformatics/`
`statistical-models-of-genomic-data/expression-programs-from-hierarchical-dirichlet-processes/`
`entropy-generality-score-of-an-expression-program.md`, which credits [G. K. Gerber,
R. D. Dowell, T. S. Jaakkola, D. K. Gifford, *Automated discovery of functional generality of
human gene expression programs* (Results, "The generality score naturally categorized programs
into a spectrum of responses to infection", and Protocol S1)][gerber2007generality] (not read;
unverified).
-/
noncomputable def generalityScore {G : ℕ} (u : {u : Fin G → ℝ≥0 // u ≠ 0}) : ℝ :=
  InformationTheory.shannonEntropy (usageShare u)

end Domains.Biology.Omics.ExpressionProgramGenerality
