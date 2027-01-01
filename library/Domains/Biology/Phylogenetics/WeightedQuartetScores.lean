/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card

/-!
# Support- and length-weighted quartet scores

Weighted ASTRAL scores a candidate species tree by the quartets that a collection of unrooted gene
trees share with it, each gene-tree quartet counting with a weight that depends on the support of
its branches, on its branch lengths, or on both. This file defines the gene trees with branch
supports and branch lengths, the quantities the weights are built from, the four per-quartet
weights and the weighted quartet score.

## Main definitions

* `GeneTree`: an unrooted gene tree on a subset of the taxa, with branch supports and lengths.
* `GeneTree.quartetIndicator`: $\delta_G(ab|cd)$.
* `GeneTree.anchorPath`: $P_G(\{a,b,c,d\})$, the branches between the two anchors.
* `GeneTree.pathLength`: $l_G(a, b)$.
* `GeneTree.supportWeight`, `GeneTree.lengthWeight`, `GeneTree.hybridWeight`: the weights.
* `QuartetWeight`, `GeneTree.weight`: the four per-quartet weights.
* `quartetWeight`: a per-quartet weight read on a four-taxon set and one of its resolutions.
* `weightedQuartetScore`: $W(S, \mathcal G)$ for a per-quartet weight, through the quartet score
  of `Cslib.Bioinformatics.Phylogenetics.Splits.quartetScore`.

## References

* [C. Zhang and S. Mirarab, *Weighting by gene tree uncertainty improves accuracy of quartet-based
  species trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
  (not read; unverified).
-/

@[expose] public section

open Finset

namespace Domains.Biology.Phylogenetics.WeightedQuartetScores

/-- **Path between two vertices of a tree.** In a tree $G$, any two vertices $u$ and $v$ are joined
by exactly one path; this is that path.

Source: introduced here. -/
noncomputable def treePath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (u v : V) :
    G.Walk u v :=
  (hG.existsUnique_path u v).choose

/-- **Gene tree with branch supports and branch lengths.** An unrooted gene tree on a subset of
the taxa $X$ is a finite tree $G$ whose leaves, the vertices of degree one, are labelled one-to-one
by a finite set of taxa and none of whose vertices has degree two, together with a support
$s_G(e) \in [0,1]$ and a length $l_G(e) \ge 0$, in substitutions per site, for each branch $e$.
No vertex of degree two and nonnegative lengths are implicit on the page and made explicit here.
The conditions that no vertex has degree two, that the supports lie in $[0,1]$ and that the lengths
are nonnegative are carried as fields; the formulas of this file do not use them.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
structure GeneTree (X : Type) where
  /-- The vertices. -/
  V : Type
  [instFintype : Fintype V]
  [instDecEq : DecidableEq V]
  /-- The tree. -/
  G : SimpleGraph V
  [instDecRel : DecidableRel G.Adj]
  isTree : G.IsTree
  /-- The taxa at the leaves. -/
  taxa : Finset X
  /-- The leaf labelling. -/
  leaf : taxa ≃ {v // G.degree v = 1}
  degree_ne_two : ∀ v, G.degree v ≠ 2
  /-- The branch supports. -/
  support : Sym2 V → ℝ
  support_mem : ∀ e ∈ G.edgeSet, support e ∈ Set.Icc 0 1
  /-- The branch lengths. -/
  len : Sym2 V → ℝ
  len_nonneg : ∀ e ∈ G.edgeSet, 0 ≤ len e

attribute [instance] GeneTree.instFintype GeneTree.instDecEq GeneTree.instDecRel

variable {X : Type}

namespace GeneTree

variable (T : GeneTree X)

/-- **Quartet indicator of a gene tree.** For a gene tree $G$ and taxa $a, b, c, d$,
$\delta_G(ab|cd)$ is $1$ when $a, b, c, d$ are four distinct leaves of $G$ and the quartet topology
that $G$ induces on them is $ab|cd$, that is, the path between the leaves $a$ and $b$ and the path
between the leaves $c$ and $d$ have no vertex in common, and $0$ otherwise, in particular when
$a, b, c, d$ are not all leaves of $G$. The characterization of the induced quartet topology by
disjoint paths is introduced here.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def quartetIndicator (a b c d : X) : ℝ := by
  classical
  exact if h : a ∈ T.taxa ∧ b ∈ T.taxa ∧ c ∈ T.taxa ∧ d ∈ T.taxa then
    if [a, b, c, d].Nodup ∧
        ∀ v ∈ (treePath T.isTree (T.leaf ⟨a, h.1⟩).1 (T.leaf ⟨b, h.2.1⟩).1).support,
          v ∉ (treePath T.isTree (T.leaf ⟨c, h.2.2.1⟩).1 (T.leaf ⟨d, h.2.2.2⟩).1).support
    then 1 else 0
  else 0

-- In a tree the three paths among three vertices meet in exactly one vertex, so `anchor` is the
-- page's anchor and its fallback value is never used.
/-- **Anchor of three leaves.** For a gene tree $G$ and three of its leaves $a, b, c$, the anchor
is the vertex where the paths among $a$, $b$ and $c$ meet: a vertex lying on the path between each
two of them, the leaf $a$ being returned if there is none.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def anchor (a b c : T.taxa) : T.V := by
  classical
  exact if h : ∃ m, m ∈ (treePath T.isTree (T.leaf a).1 (T.leaf b).1).support ∧
      m ∈ (treePath T.isTree (T.leaf b).1 (T.leaf c).1).support ∧
      m ∈ (treePath T.isTree (T.leaf a).1 (T.leaf c).1).support then h.choose
    else (T.leaf a).1

/-- **Branches between the anchors.** For a gene tree $G$ and four of its leaves $a, b, c, d$,
$P_G(\{a,b,c,d\})$ is the set of branches on the path between the two anchors of $ab|cd$: the
vertex where the paths among $a, b, c$ meet and the vertex where the paths among $b, c, d$ meet.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def anchorPath (a b c d : T.taxa) : Finset (Sym2 T.V) :=
  (treePath T.isTree (T.anchor a b c) (T.anchor b c d)).edges.toFinset

/-- **Path length between two leaves.** For a gene tree $G$ and two of its leaves $a$ and $b$,
$l_G(a, b)$ is the sum of the lengths, in substitutions per site, of the branches on the path
from $a$ to $b$.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def pathLength (a b : T.taxa) : ℝ :=
  ((treePath T.isTree (T.leaf a).1 (T.leaf b).1).edges.map T.len).sum

/-- **Support weight of a gene-tree quartet.** For a gene tree $G$ and taxa $a, b, c, d$,
$w_G(ab|cd) = \Big(1 - \prod_{e \in P_G(\{a,b,c,d\})} (1 - s_G(e))\Big)\,\delta_G(ab|cd)$, which is
$0$ unless $a, b, c, d$ are leaves of $G$.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def supportWeight (a b c d : X) : ℝ := by
  classical
  exact if h : a ∈ T.taxa ∧ b ∈ T.taxa ∧ c ∈ T.taxa ∧ d ∈ T.taxa then
    (1 - ∏ e ∈ T.anchorPath ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2⟩, (1 - T.support e)) *
      T.quartetIndicator a b c d
  else 0

/-- **Length weight of a gene-tree quartet.** For a gene tree $G$ and taxa $a, b, c, d$,
$w_G(ab|cd) = e^{-(l_G(a,b) + l_G(c,d))}\,\delta_G(ab|cd)$, which is $0$ unless $a, b, c, d$ are
leaves of $G$.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def lengthWeight (a b c d : X) : ℝ := by
  classical
  exact if h : a ∈ T.taxa ∧ b ∈ T.taxa ∧ c ∈ T.taxa ∧ d ∈ T.taxa then
    Real.exp (-(T.pathLength ⟨a, h.1⟩ ⟨b, h.2.1⟩ + T.pathLength ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2⟩)) *
      T.quartetIndicator a b c d
  else 0

/-- **Hybrid weight of a gene-tree quartet.** For a gene tree $G$ and taxa $a, b, c, d$, the hybrid
weight is the product of the support factor $1 - \prod_{e \in P_G(\{a,b,c,d\})} (1 - s_G(e))$, the
length factor $e^{-(l_G(a,b) + l_G(c,d))}$ and $\delta_G(ab|cd)$, which is $0$ unless
$a, b, c, d$ are leaves of $G$.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def hybridWeight (a b c d : X) : ℝ := by
  classical
  exact if h : a ∈ T.taxa ∧ b ∈ T.taxa ∧ c ∈ T.taxa ∧ d ∈ T.taxa then
    (1 - ∏ e ∈ T.anchorPath ⟨a, h.1⟩ ⟨b, h.2.1⟩ ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2⟩, (1 - T.support e)) *
      Real.exp (-(T.pathLength ⟨a, h.1⟩ ⟨b, h.2.1⟩ + T.pathLength ⟨c, h.2.2.1⟩ ⟨d, h.2.2.2⟩)) *
        T.quartetIndicator a b c d
  else 0

end GeneTree

/-- **The four per-quartet weights.** Weighted ASTRAL uses one of four per-quartet weights: the
unweighted weight, the support weight, the length weight and the hybrid weight.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
inductive QuartetWeight
  /-- The unweighted weight $w_G(ab|cd) = \delta_G(ab|cd)$. -/
  | unweighted
  /-- The support weight. -/
  | support
  /-- The length weight. -/
  | length
  /-- The hybrid weight. -/
  | hybrid

namespace GeneTree

variable (T : GeneTree X)

/-- **A per-quartet weight of a gene tree.** For a gene tree $G$, one of the four per-quartet
weights and taxa $a, b, c, d$, the weight $w_G(ab|cd)$: $\delta_G(ab|cd)$ for the unweighted
weight, and the support, length or hybrid weight of $ab|cd$ otherwise.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def weight : QuartetWeight → X → X → X → X → ℝ
  | .unweighted => T.quartetIndicator
  | .support => T.supportWeight
  | .length => T.lengthWeight
  | .hybrid => T.hybridWeight

end GeneTree

-- When `δ_G(ab|cd) = 1`, the two anchors and the path length `l_G(a,b) + l_G(c,d)` are the same
-- for the 8 ways of writing `ab|cd`, so each of the four weights takes the same value on them and
-- `quartetWeight` does not depend on the choice of `a, b, c, d`.
/-- **A per-quartet weight on a resolution.** For a per-quartet weight $w$, written on four
taxa $a, b, c, d$ as $w(ab|cd)$, a four-taxon set $Q$ and a resolution $\rho$ of $Q$ into two
pairs, the weight of $\rho$ is $w(ab|cd)$ for taxa with $Q = \{a,b,c,d\}$ and
$\rho = \{\{a,b\},\{c,d\}\}$, chosen among such taxa, and $0$ when $\rho$ is not such a
resolution; reading a weight on a resolution is introduced here.

Source: introduced here. -/
noncomputable def quartetWeight (w : X → X → X → X → ℝ) (Q : Finset X)
    (ρ : Finset (Finset X)) : ℝ := by
  classical
  exact if h : ∃ x : X × X × X × X, [x.1, x.2.1, x.2.2.1, x.2.2.2].Nodup ∧
      Q = {x.1, x.2.1, x.2.2.1, x.2.2.2} ∧ ρ = {{x.1, x.2.1}, {x.2.2.1, x.2.2.2}} then
    w h.choose.1 h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2
  else 0

/-- **Weighted quartet score of a species tree.** For a candidate species tree $S$, an unrooted
binary tree on the taxa, a finite family $\mathcal G$ of gene trees and one of the four
per-quartet weights $w$ (`QuartetWeight`),

$$
W(S, \mathcal G) = \sum_{G \in \mathcal G} \sum_{Q \in \mathcal Q(S)} w_G(S{\restriction}Q),
$$

where $\mathcal Q(S)$ is the set of all sets of four of its leaves and $S{\restriction}Q$ is the
quartet topology that $S$ induces on $Q$: for each gene tree, the quartet score of $S$
(`Cslib.Bioinformatics.Phylogenetics.Splits.quartetScore`) for the weights of the gene tree read on
the resolutions (`quartetWeight`). Allowing the family $\mathcal G$ to repeat a gene tree, which is
then counted with its multiplicity, is introduced here; a set of $k$ gene trees is the intended
family.

Source: as defined on the repository page `weighted-quartet-score-of-a-species-tree.md` in the
folder `support-and-length-weighted-quartet-scores/` of
`graph/roadmap/Biology/phylogenetics/inference-and-comparison/`
`constrained-tree-merging-and-skyline-models/phylogenetic-dating-and-birth-death-diversification/`
`gene-trees-species-trees-and-reconciliation/`, which credits [C. Zhang and S. Mirarab,
*Weighting by gene tree uncertainty improves accuracy of quartet-based species
trees*][zhang2022weighting] (Materials and Methods, Theoretical Results, Eqs. (1)–(5))
(not read; unverified). -/
noncomputable def weightedQuartetScore [Fintype X] [DecidableEq X] {k : ℕ}
    (S : MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.UnrootedBinaryTree X)
    (𝒢 : Fin k → GeneTree X) (w : QuartetWeight) : ℝ :=
  ∑ i, Cslib.Bioinformatics.Phylogenetics.Splits.quartetScore (quartetWeight ((𝒢 i).weight w)) S

end Domains.Biology.Phylogenetics.WeightedQuartetScores
