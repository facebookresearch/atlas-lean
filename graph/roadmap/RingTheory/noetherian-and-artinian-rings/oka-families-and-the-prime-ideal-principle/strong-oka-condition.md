# The strong Oka condition for a family of ideals

Let $R$ be a commutative ring with identity. For ideals $I,J$ let $I+J$ be their sum and let $(I:J)=\{r\in R:rJ\subseteq I\}$. A family $\mathcal F$ of ideals is **strongly Oka** when $R\in\mathcal F$ and, for every pair of ideals $I,J$,

$$ I+J\in\mathcal F\quad\text{and}\quad(I:J)\in\mathcal F\quad\Longrightarrow\quad I\in\mathcal F. $$

The second ideal $J$ ranges over all ideals, with no principality restriction.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)

## Proof depends on

None; this is a definition.

## Expansion

The definition needs statement pages for the sum of two ideals and the colon by an arbitrary ideal, not just the special colon by one element. The general ideal page supplies the unit ideal.

## Related results

- [Sum, intersection and product of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Colon of two ideals](https://github.com/facebookresearch/atlas-lean/blob/663630daf529d73a9d8a8100d07ef7235c8b87e4/graph/roadmap/RingTheory/commutative-rings/operations-on-ideals/colon-ideal.md)

## Sources

- T. Y. Lam and M. L. Reyes, [*A Prime Ideal Principle in Commutative Algebra*](https://www.math.uci.edu/~mreyes/oka1.pdf), *Journal of Algebra* 319 (2008), 3006–3027, §2, Definition 2.1 (strong Oka alternative), author PDF p. 3, with the two-ideal colon notation from the end of §1 on the same page.
