/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic

/-!
# Segregating sites

A bi-allelic site on a finite set `X` of taxa is described by its pattern, the set `B ⊆ X` of
taxa in state `1`. The site segregates over a set `A` of taxa when it is not constant on `A`,
that is, when `A` meets both `B` and `X \ B`; `segregatingPatterns A` is the set of these
patterns. For real weights `p` on the patterns, such as site-pattern probabilities,
`segregationWeight p A` is the total weight of the patterns segregating over `A`, and
`symmetrizedWeight p` averages each pattern with its complement. Applied to the halved split
weights `Domains.Biology.Phylogenetics.FairProportionShapley.splitEqualShare` of a weighting of
the splits of `X`, `segregationWeight` gives the split-based phylogenetic diversity.

## References

- [D. Bryant and S. Klaere, *The link between segregation and phylogenetic diversity*
  (§2, p. 4, and §3, equations (9) and (10), p. 7)][bryant2010segregation].
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.SegregationDiversity

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- **Site patterns that segregate over a set of taxa**

Let $X$ be a finite set of taxa and $A \subseteq X$. A bi-allelic site whose taxa in state $1$
form the set $B \subseteq X$ segregates over $A$ when it is not constant on $A$, that is, when
both $A \cap B$ and $A \setminus B$ are nonempty. This is the set

$$\mathcal{S}_A = \{B \subseteq X : A \cap B \neq \emptyset,\ A \setminus B \neq \emptyset\}$$

of those patterns $B$.

Source: [D. Bryant and S. Klaere, *The link between segregation and phylogenetic diversity*
(§2, p. 4)][bryant2010segregation]. -/
def segregatingPatterns (A : Finset X) : Finset (Finset X) :=
  Finset.univ.filter fun B => (A ∩ B).Nonempty ∧ (A \ B).Nonempty

/-- **Symmetrized site-pattern weights**

Let $X$ be a finite set of taxa and $p$ a real weight $p_B$ on each pattern $B \subseteq X$, for
example the probability that a site has state $1$ exactly on $B$. The symmetrized weight of $B$
is the mean $\tilde p_B = (p_B + p_{X \setminus B})/2$ of the weights of $B$ and of its
complement.

Source: introduced here, for the symmetrised probabilities $\tilde p$ of [D. Bryant and S. Klaere,
*The link between segregation and phylogenetic diversity* (§2, p. 4)][bryant2010segregation],
which are defined there for site-pattern probabilities $p_B \ge 0$ with $\sum_B p_B = 1$. -/
noncomputable def symmetrizedWeight (p : Finset X → ℝ) (B : Finset X) : ℝ :=
  (p B + p Bᶜ) / 2

/-- **Segregation weight of a set of taxa**

Let $X$ be a finite set of taxa, $A \subseteq X$, and $p$ a real weight $p_B$ on each pattern
$B \subseteq X$. The segregation weight of $A$ is the total weight

$$s_A = \sum_{B \in \mathcal{S}_A} p_B$$

of the patterns that segregate over $A$, the set $\mathcal{S}_A$ of those $B$ for which
$A \cap B$ and $A \setminus B$ are nonempty (`segregatingPatterns`). When $p_B$ is the
probability that a site has state $1$ exactly on $B$, $s_A$ is the probability that a site
segregates over $A$.

Source: introduced here, for the probability $s_A$ of segregation of [D. Bryant and S. Klaere,
*The link between segregation and phylogenetic diversity* (§2, equation (3),
p. 4)][bryant2010segregation], which is defined there for site-pattern probabilities $p_B \ge 0$
with $\sum_B p_B = 1$. -/
noncomputable def segregationWeight (p : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ B ∈ segregatingPatterns A, p B

end Domains.Biology.Phylogenetics.SegregationDiversity
