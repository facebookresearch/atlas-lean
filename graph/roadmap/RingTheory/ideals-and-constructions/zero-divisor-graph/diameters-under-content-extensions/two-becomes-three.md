# Pairwise annihilators and the jump from diameter two to three

Let $R$ be a commutative ring with identity and at least three distinct nonzero zero-divisors. Let $B$ be a content $R$-algebra not isomorphic to $R$ as a ring. Assume its content map is onto the set of finitely generated ideals of $R$: every such ideal is $c(b)$ for some $b\in B$. Write $\delta(A)=\operatorname{diam}\Gamma(A)$, with vertices the nonzero zero-divisors of $A$ and edges between distinct elements whose product is zero. Then $\delta(R)=2$ and $\delta(B)=3$ if and only if all three conditions hold:

1. $Z(R)$ is an ideal of $R$.
2. $R$ does not have Property (A).
3. For every pair of nonzero zero-divisors $x,y$ of $R$ there is a nonzero $s\in R$ such that $sx=sy=0$.

Condition 3 concerns two elements at a time. Condition 2 means there is a finitely generated ideal contained in $Z(R)$ for which **no** nonzero element annihilates the whole ideal.

## Depends on

- [Content of an element and the content-algebra conditions](content-algebra.md)
- [Distances in the nonempty zero-divisor graph](diameter-range.md)
- [Property (A) for ideals contained in the zero divisors](property-a.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [Diameter cannot decrease in a content extension](diameter-monotonicity.md)
- [Distances in the nonempty zero-divisor graph](diameter-range.md)
- [Two ring-theoretic ways for the zero-divisor graph to have diameter two](diameter-two-test.md)
- [When a content extension preserves diameter two](two-stays-two.md)
- [When zero divisors form an ideal in a content extension](primal-transfer.md)

## Expansion

For the direction from the ring conditions to the diameter jump, first exclude $Z(R)^2=0$ using failure of Property (A); the pairwise-annihilator condition is not enough by itself to give diameter two. To rule out diameter two upstairs, the proof on p. 10 uses the one- or two-prime alternatives for a diameter-two graph and the onto-content implication of Theorem 18(3). For the converse use the single-ring diameter-two criterion and Theorem 26(1) to exclude the reduced alternative and then Property (A).

## Related results

- [The graph of ideals with nonzero annihilator](https://github.com/facebookresearch/atlas-lean/blob/524b73bb1c92e673fa134b2fc6972709058dbfca/graph/roadmap/RingTheory/ideals-and-constructions/zero-divisor-graph/annihilating-ideals-and-chain-conditions/ideal-vertices.md)

## Sources

- P. Nasehpour, [*Zero-divisors of content algebras*](https://arxiv.org/pdf/1006.4290v2), Archivum Mathematicum (Brno) 46 (2010), 237–249; locators in arXiv:1006.4290v2, §5, Theorem 26(2), p. 10, and the end of its proof on p. 11; §4, Definition 11, p. 5. The auxiliary onto-content result used in the proof is Theorem 18(3), pp. 6–7.
