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
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)

## Proof depends on

- [Diameter cannot decrease in a content extension](diameter-monotonicity.md)
- [Distances in the nonempty zero-divisor graph](diameter-range.md)
- [Two ring-theoretic ways for the zero-divisor graph to have diameter two](diameter-two-test.md)
- [When a content extension preserves diameter two](two-stays-two.md)
- [When zero divisors form an ideal in a content extension](primal-transfer.md)
- [Minimal primes of a content algebra](minimal-primes-extend.md)
- [The nilradical of a content algebra](nilradical-extends.md)

## Expansion

For the direction from the ring conditions to the diameter jump, first exclude $Z(R)^2=0$ using failure of Property (A); the pairwise-annihilator condition is not enough by itself to give diameter two. To rule out diameter two upstairs, apply the diameter-two criterion to $B$: the primal alternative would make $R$ have Property (A) by Theorem 22(3), and the reduced alternative would make $R$ reduced with exactly two minimal primes by the minimal-prime and nilradical transfers, so $Z(R)$ would be the union of two incomparable primes and not an ideal. For the converse use the single-ring diameter-two criterion and Theorem 26(1) to exclude the reduced alternative and then Property (A).

## Sources

- P. Nasehpour, [*Zero-divisors of content algebras*](https://arxiv.org/pdf/1006.4290v2), Archivum Mathematicum (Brno) 46 (2010), 237–249; locators in arXiv:1006.4290v2, §5, Theorem 26(2), p. 10, and the end of its proof on p. 11; §4, Definition 11, p. 5. The auxiliary onto-content result used in the proof is Theorem 18(3), pp. 6–7.
