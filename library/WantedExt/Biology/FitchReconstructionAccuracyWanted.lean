/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.FitchReconstructionAccuracy

/-!
# Fitch's algorithm with all taxa on ultrametric trees

This module states, for the symmetric `r`-state model on a rooted binary tree whose taxa all
have the same change probability `p` from the root (an ultrametric tree) and for `r = 2`, `3`
and `4`, that the accuracy of Fitch's algorithm applied to all taxa is at least `1 - (r - 1) p`
and at least its accuracy with one taxon or with two taxa (`reconstructionAccuracy_leaf_eq` and
`reconstructionAccuracy_pair_eq` give those as `1 - (r - 1) p`). Herbst and Fischer prove the
cases `r = 3` and `r = 4` and report the case `r = 2` as proved earlier.

## References

* [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence reconstruction for
  ultrametric trees with parsimony*][herbst2017accuracy]
-/

public section

namespace Domains.Biology.Phylogenetics.FitchReconstructionAccuracy

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning

/-- **Fitch's algorithm with all taxa on ultrametric trees: accuracy at least $1 - (r - 1)p$.**
Let $S$ be a finite set of $r$ states with $r \in \{2, 3, 4\}$, $L$ a finite set of taxa and $t$
a rooted binary tree whose leaves are labelled by $L$, every taxon labelling exactly one leaf,
carrying the symmetric model $N_r$ on its edges: along every edge $e$ the state changes to each
other state with probability $p_e$, where $0 \le p_e \le 1/r$. Let $\alpha \in S$ and
$p \in \mathbb{R}$ be such that, given that the root is in state $\alpha$, every taxon is in
state $\beta$ with probability $p$ for every state $\beta \ne \alpha$: the tree is ultrametric in
the sense the source uses. For a character $f : L \to S$ at the leaves and a rooted binary tree
$t'$ whose leaves are labelled by taxa, let $\mathrm{MP}(f, t') \subseteq S$ be the set that
Fitch's algorithm returns at the root of $t'$ (a leaf gets the set holding the state of its
label, and an internal vertex whose children have the sets $A$ and $B$ gets $A \cap B$ if it is
nonempty and $A \cup B$ otherwise), and let $\mathbb{P}(\mathrm{MP}(f, t') = R \mid \rho = \alpha)$
be the probability that this set is $R$, given that the root $\rho$ of $t$ is in state $\alpha$.
The reconstruction accuracy of Fitch's algorithm on $t'$ is

$$RA(t') = \sum_{R \subseteq S,\ \alpha \in R} \frac{1}{|R|}\,
\mathbb{P}(\mathrm{MP}(f, t') = R \mid \rho = \alpha).$$

Then Fitch's algorithm applied to all taxa has $RA(t) \ge 1 - (r - 1)p$, that is $1 - p$,
$1 - 2p$ and $1 - 3p$ for $r = 2$, $3$ and $4$, and $RA(t) \ge RA(t')$ whenever $t'$ is a single
leaf (one taxon) or a root with two leaves (two taxa).

Source: [L. Herbst and M. Fischer, *On the accuracy of ancestral sequence reconstruction for
ultrametric trees with parsimony* (Theorem 1 and Corollary 2, pp. 7 and 16; Theorem 2 and
Corollary 4, pp. 17 and 42–43)][herbst2017accuracy] for $r = 4$ and $r = 3$, which states them
for rooted binary phylogenetic trees with at least two leaves (Section 2, p. 3) and calls a tree
ultrametric when the expected number of substitutions from the root is the same for every leaf
(Section 2, pp. 3–4), taking the change probability $p$ from the root to be the same for every
leaf (Section 3, p. 7; Section 5, p. 17). For $r = 2$ the source states that the comparisons
with one taxon and with two taxa were proved earlier (Abstract, p. 1; Section 1, p. 2); the
source does not prove the case $r = 2$. -/
public theorem_wanted reconstructionAccuracy_self_ge {L S : Type*} [Fintype L] [DecidableEq L]
    [Fintype S] [DecidableEq S]
    (hS : Fintype.card S = 2 ∨ Fintype.card S = 3 ∨ Fintype.card S = 4)
    (t : Tree L S ℝ) (ht : IsSymmetricModel t)
    (hlab : leafLabels t = (Finset.univ : Finset L).val) (α : S) (p : ℝ)
    (hp : ∀ x β, β ≠ α → leafStateProb t x α β = p) :
    1 - ((Fintype.card S : ℝ) - 1) * p ≤ reconstructionAccuracy t t α ∧
      (∀ x : L, reconstructionAccuracy t (.leaf x : Tree L S ℝ) α ≤
        reconstructionAccuracy t t α) ∧
      ∀ (x₁ x₂ : L) (P Q : S → S → ℝ),
        reconstructionAccuracy t (.node P (.leaf x₁) Q (.leaf x₂)) α ≤
          reconstructionAccuracy t t α

end Domains.Biology.Phylogenetics.FitchReconstructionAccuracy
