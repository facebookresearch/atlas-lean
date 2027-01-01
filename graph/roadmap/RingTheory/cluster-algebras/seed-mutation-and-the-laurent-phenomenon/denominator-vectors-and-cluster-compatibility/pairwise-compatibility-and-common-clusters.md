# Pairwise compatible cluster variables lie in a common cluster

Work in a rank-$n$ cluster algebra $\mathcal A$ with skew-symmetrizable exchange matrices. Given cluster variables $x$ and $y$, take a reference cluster containing $y$ and let $d(y,x)$ be the $y$-coordinate of the denominator vector of $x$ in that cluster. Call the variables **compatible** when $d(y,x)\le 0$. By the denominator-coordinate trichotomy, this test is independent of the reference cluster and its truth is unchanged when the variables are interchanged. For distinct variables it is exactly the test $d(y,x)=0$.

Let $U=\{x_1,\ldots,x_p\}$ be a set of distinct cluster variables.

1. Every pair in $U$ is compatible if and only if $U$ is contained in a single cluster of $\mathcal A$. In that case $p\le n$.
2. $U$ is maximal under inclusion among pairwise compatible sets of cluster variables if and only if $U$ is itself a cluster. In that case $p=n$.

In particular, if each pair of variables in a collection occurs in some cluster, there is a cluster containing the entire collection. The clusters used to check the individual pairs need not have been the same.

## Depends on

- [What a denominator coordinate tells us about two cluster variables](denominator-coordinate-trichotomy.md), for $d(y,x)$ and its interpretation as a compatibility test.
- [Cluster variables of a seed pattern](../cluster-variables.md) and Cao–Li, Definitions 2.1–2.4 (v2, p. 4), for clusters in a rank-$n$ pattern. Maximality is with respect to the cluster variables of this algebra.

## Proof depends on

- [What a denominator coordinate tells us about two cluster variables](denominator-coordinate-trichotomy.md), for compatibility of variables taken from one cluster.
- Cao–Li, Lemma 7.3 (v2, pp. 20–21), extends a subset of a cluster by a variable compatible with every member of that subset: a possibly different cluster contains the enlarged set. This is the step that cannot be inferred from pairwise co-occurrence alone in an arbitrary set system.
- [A compatible variable extends a subset of a cluster](compatible-variable-extends-cluster-subset.md), for the step that adds one variable while keeping all variables already placed.

## Expansion


Start with the empty subset of any cluster. After placing $x_1,\ldots,x_k$ in a cluster, apply the one-variable extension lemma to that subset and $x_{k+1}$; pairwise compatibility supplies its hypothesis even if the witnessing cluster changes at each step. Conversely, variables in one cluster are pairwise compatible, and a proper subset can be enlarged within that cluster. The remaining proof expansion is to develop the principal-coefficient argument for the extension lemma, including how the projected $g$-vector comparison leads to a cluster-monomial comparison.

## Sources

- P. Cao and F. Li, [*The enough $g$-pairs property and denominator vectors of cluster algebras*](https://doi.org/10.1007/s00208-020-02033-1), *Mathematische Annalen* **377** (2020), nos. 3–4, 1547–1572. Locators for [arXiv:1803.05281v2](https://arxiv.org/pdf/1803.05281v2): Definition 7.1, Remark 7.2 and the definition of compatible sets, p. 20; Theorem 7.4 and Corollary 7.5, p. 21. Immediately before Corollary 7.5, Cao and Li credit its conjectural formulation to Fomin, Shapiro and Thurston.
