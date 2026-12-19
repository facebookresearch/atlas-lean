# Rescaling the translation subspace preserves the irreducible count

Let $q=p^k$ with $p$ prime and $k\ge1$, and let $S$ be a nonzero $\mathbb F_p$-subspace of $\mathbb F_q$. For $n\ge1$, let $C_S(n)$ be the set of monic irreducible polynomials of degree $n$ over $\mathbb F_q$ fixed by all translations $X\mapsto X+s$ for $s\in S$. Given $a\in\mathbb F_q^\times$, write $aS=\{as:s\in S\}$. The map

$$C_S(n)\longrightarrow C_{aS}(n),\qquad f(X)\longmapsto a^n f(a^{-1}X)$$

is a bijection. In particular these two sets have the same cardinality. The factor $a^n$ keeps the transformed polynomial monic.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Submodule](../../../Algebra/modules/submodule.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Polynomial shift](../../../Analysis/special-functions/bernoulli-polylog-clausen/inverting-shift-and-difference-operators/chapter5-polynomial-shift.md)

## Proof depends on

- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for scaling the variable and its leading coefficient.
- [Irreducible elements in a monoid](../../../Algebra/divisibility-and-gcd/irreducible-elements.md), for transporting factorizations by invertible change of variable and multiplication by a unit.
- [Rescaling transports translation invariance](rescaling-transports-translation-invariance.md)
- [Normalized rescaling is injective on monic irreducibles](normalized-rescaling-injective.md)

## Expansion


The proof dependencies separate transport of translation invariance from injectivity on monic irreducibles of a fixed degree. Formalize the restriction to $C_S(n)$ and $C_{aS}(n)$ and verify that normalized rescaling by $a^{-1}$ is its inverse.

## Related results

- [How scaling a subspace changes its root polynomial](https://github.com/facebookresearch/atlas-lean/blob/79383ce606882d0fa339590c7b66a76c84b6e166/graph/roadmap/Algebra/zeros-of-polynomials/subspace-polynomials-over-finite-fields/scaling.md)

## Sources

- Lucas Reis, [*The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q*](https://arxiv.org/pdf/1608.03915v2), arXiv:1608.03915v2 (4 September 2016), §2, Remark 1, Definition 1 and Lemma 1, pp. 2–3. In the [journal version](https://doi.org/10.1016/j.jpaa.2017.06.008), *The action of GL₂(𝔽q) on irreducible polynomials over 𝔽q, revisited*, Journal of Pure and Applied Algebra 222 (2018), Remark 2.2 and Lemma 2.4, pp. 1088–1089, the sets being compared are introduced for $n\ge2$. When $n=1$ both sets are empty: translating $X+c$ by a nonzero element changes its constant coefficient.
