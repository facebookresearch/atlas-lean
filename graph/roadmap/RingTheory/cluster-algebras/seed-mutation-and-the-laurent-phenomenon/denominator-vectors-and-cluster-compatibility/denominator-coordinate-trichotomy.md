# What a denominator coordinate tells us about two cluster variables

Fix a rank-$n$ cluster algebra $\mathcal A$ whose exchange matrices are skew-symmetrizable. Its coefficient semifield is $\mathbb P$ and its ground ring is $\mathbb Z\mathbb P$. Choose a reference cluster $\mathbf u=(u_1,\ldots,u_n)$. For a cluster variable $x$, write its Laurent expansion in this cluster as $x=\sum_{\nu}c_\nu\mathbf u^\nu$, with $\nu\in\mathbb Z^n$. The $j$th coordinate of the **denominator vector** is

$$
d_j=-\min\{\nu_j:c_\nu\ne 0\}.
$$

Equivalently, $x=f(\mathbf u)/(u_1^{d_1}\cdots u_n^{d_n})$, where $f\in(\mathbb Z\mathbb P)[u_1,\ldots,u_n]$ and none of the $u_i$ divides $f$.

Fix $y=u_j$. This coordinate depends only on the ordered pair $(y,x)$: choosing a different reference cluster containing $y$ and taking its $y$-coordinate gives the same integer. Write it as $d(y,x)$. There are exactly three cases:

- $d(y,x)=-1$ if and only if $x=y$.
- $d(y,x)=0$ if and only if $x\ne y$ and some cluster contains both.
- $d(y,x)>0$ if and only if no cluster contains both.

In particular, if $x$ is outside the reference cluster, every coordinate of its denominator vector is nonnegative.

## Depends on

- [Skew-symmetrizable integer matrix](../is-skew-symmetrizable.md), for the exchange-matrix hypothesis.
- [Cluster variables of a seed pattern](../cluster-variables.md), for the variables whose co-occurrence is tested.
- [Laurent polynomials in the initial cluster](../laurent-subalgebra.md), for the integer exponents. The [Laurent phenomenon (coefficient-free)](../laurent-phenomenon.md) gives the expansion in its special case; Cao–Li, Theorem 2.6(i) (arXiv v2, p. 5), gives the expansion over $\mathbb Z\mathbb P$ used here.

## Proof depends on

- [Iterated seed mutation](../mutate-seq.md) and Cao–Li, Theorem 6.2 (v2, pp. 16–17): two reference clusters containing $y$ can be connected while retaining $y$. Proposition 2.8 (pp. 5–6) preserves its coordinate at each step.
- Cao–Li, Proposition 2.9 (v2, p. 6) and Proposition 6.1 (p. 16), permit the proof to use principal coefficients without imposing them in the statement. Corollary 5.3 (p. 14) supplies the coordinate bound and the cluster-membership tests used in the trichotomy.
- [Mutation preserves denominator coordinates at unchanged positions](denominator-coordinates-under-reference-mutation.md), for the single-step comparison of reference clusters.
- [Seeds containing prescribed cluster variables form a connected subgraph](exchange-graph-fixed-variable-connectivity.md), for the path between reference seeds that retains $y$.
- [Denominator matrices follow a recurrence independent of coefficients](denominator-matrix-mutation-recurrence.md), for comparing the same denominator coordinate in different coefficient systems.
- [The omitted row of a relative g-vector matrix detects cluster membership](omitted-row-g-pair-sign-test.md), for the sign test in the auxiliary cluster used in Corollary 5.3.

## Expansion


Separate reference-cluster independence from the sign test. For distinct variables already in one cluster, expanding one in that cluster makes the other variable’s denominator coordinate zero. For the converse use the cluster provided by Corollary 5.3, as in the proof of Theorem 6.3.

For reference-cluster independence, connect the two reference seeds by mutations that retain $y$ and apply one-step coordinate invariance along the path. For the sign test, use the denominator-matrix recurrence to compare coefficient systems and the omitted-row lemma to read off the coordinate in the auxiliary cluster. The remaining ingredients are the existence of the required $g$-pair (Theorem 4.8, as used in Corollary 5.3) and the identification of cluster variables across coefficient systems (Proposition 6.1(i)).

## Sources

- P. Cao and F. Li, [*The enough $g$-pairs property and denominator vectors of cluster algebras*](https://doi.org/10.1007/s00208-020-02033-1), *Mathematische Annalen* **377** (2020), nos. 3–4, 1547–1572. Locators for [arXiv:1803.05281v2](https://arxiv.org/pdf/1803.05281v2): §2.2 and equation (1), p. 5; Theorem 6.3 and proof, pp. 17–18; Definition 7.1, p. 20. Cao and Li identify the denominator-vector conjecture on p. 1 (Conjecture 1.1) as due to Fomin and Zelevinsky.
