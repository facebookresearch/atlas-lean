# When a content extension preserves diameter one

Let $R$ be a commutative ring with identity and at least one nonzero zero-divisor. Let $B$ be a content $R$-algebra, not isomorphic to $R$ as a ring. Write $\delta(A)=\operatorname{diam}\Gamma(A)$, with vertices the nonzero zero-divisors of $A$ and edges between distinct elements whose product is zero. Then $\delta(R)=\delta(B)=1$ if and only if $R$ is nonreduced, has at least two nonzero zero-divisors and $Z(R)^2=0$. Here the last equality means that $xy=0$ for **all** $x,y\in Z(R)$, including $x=y$. A graph with just one vertex is not a diameter-one graph.

## Depends on

- [Content of an element and the content-algebra conditions](content-algebra.md)
- [Distances in the nonempty zero-divisor graph](diameter-range.md)
- [Vanishing of products of zero divisors transfers to a content algebra](zero-products.md)
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

- [Vanishing of products of zero divisors transfers to a content algebra](zero-products.md)
- [Distances in the nonempty zero-divisor graph](diameter-range.md)
- [Adjacency in the zero-divisor graph](../adj-iff.md)
- [Product decompositions and idempotents](../../products-of-rings-and-fields/ring-product-iff-nontrivial-idempotent.md)

## Expansion

The proof needs the complete-graph characterization for commutative rings, including the reduced exceptional ring. Use vanishing of products upstairs rather than allowing loops at square-zero elements.

## Related results

- [The common-annihilator lower bound on vertex connectivity](https://github.com/facebookresearch/atlas-lean/blob/c87c882e452511ef8a0b8e9c36403454b731e848/graph/roadmap/RingTheory/ideals-and-constructions/zero-divisor-graph/connectivity-of-finite-local-zero-divisor-graphs/local-connectivity-bounds.md)

## Sources

- P. Nasehpour, [*Zero-divisors of content algebras*](https://arxiv.org/pdf/1006.4290v2), Archivum Mathematicum (Brno) 46 (2010), 237–249; locators in arXiv:1006.4290v2, §5, Theorem 25(2), p. 9 and proof on pp. 9–10; nonempty graph conventions, p. 8.
