# The greedy elements form a positive integral basis

Let $b,c$ be positive integers. In the coefficient-free rank-two algebra $\mathcal A(b,c)\subset\mathbb Q(x_1,x_2)$ over $\mathbb Z$, take the greedy elements $x[a_1,a_2]$ indexed by $(a_1,a_2)\in\mathbb Z^2$ relative to the chosen initial cluster.

Call an element *positive* if it is nonzero and its Laurent coefficients are all nonnegative integers in **every** cluster. Equivalently it is nonzero in the intersection of the Laurent semirings $\mathbb Z_{\ge0}[x_m^{\pm1},x_{m+1}^{\pm1}]$ over $m\in\mathbb Z$. A positive element is *indecomposable* if it is not a sum of two positive elements. A cluster monomial is $x_m^i x_{m+1}^j$ with $i,j\ge0$, from a single cluster.

Each greedy element is positive and indecomposable in this additive sense. Together the greedy elements form a $\mathbb Z$-basis: every element of $\mathcal A(b,c)$ has a unique finite integer linear combination of them as its expansion. Choosing another initial cluster gives the same set of basis elements. This set contains every cluster monomial.

## Depends on

- [Greedy coefficient rule in rank two](greedy-coefficient-rule.md)
- [Existence and uniqueness for the greedy coefficient recurrence](pointed-coefficients-determine-a-greedy-element.md), for the greedy elements $x[a_1,a_2]$ named in the statement.
- [Initial cluster of the ambient field](../../seed-mutation-and-the-laurent-phenomenon/initial-cluster.md)
- [Cluster variables of a seed pattern](../../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md)
- [Laurent polynomials in the initial cluster](../../seed-mutation-and-the-laurent-phenomenon/laurent-subalgebra.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md), for a basis over $\mathbb Z$, with finitely supported coordinates.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md), with integer scalars.

## Proof depends on

- [Existence and uniqueness for the greedy coefficient recurrence](pointed-coefficients-determine-a-greedy-element.md), for the pointed elements indexed by all integer pairs.
- [Laurent phenomenon in rank two](../../seed-mutation-and-the-laurent-phenomenon/rank-two-seq-mem-laurent-subalgebra.md), for the Laurent expansions in cluster coordinates.
- [Seed mutation in rank two is the rank-two recurrence](../mutate-seq-rank-two-matrix.md), for passage between adjacent clusters.

Lee–Li–Zelevinsky use the coefficient lower bound in Proposition 1.5 once positivity is known, and the cluster symmetries of Proposition 1.8 for the independence of the initial cluster and inclusion of cluster monomials. For the basis assertion, §6 compares the greedy family with the standard monomials in (6.1): Lemma 6.1 gives a finite triangular change with unit diagonal on the relevant finite families.

## Expansion

Formalize parts (b)–(e) of Theorem 1.7 (arXiv:1208.2391v3, p. 4). Use (1.3) for positivity in every cluster and Definition 1.1 for additive indecomposability. Initial-cluster independence is a statement about the basis set, not fixed labels for its elements.

## Related results

- [Cluster variables of type $A_2$](../rank-two-seq-one-one-laurent.md)

## Sources

- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://doi.org/10.1007/s00029-012-0115-1), *Selecta Mathematica (N.S.)* **20** (2014), no. 1, 57–82. Locators in the authors’ [arXiv:1208.2391v3](https://arxiv.org/pdf/1208.2391v3): §1, (1.3) and Definition 1.1, p. 2 (the convention on indecomposable positive elements follows Sherman–Zelevinsky as recalled there); Theorem 1.7(b)–(e), p. 4, and the proof outline, pp. 7–8; §6, pp. 21–23. The standard-monomial basis used there is Berenstein–Fomin–Zelevinsky, Theorem 1.16, as recalled in (6.1) on p. 21.
