# The least ideal defining a Frobenius root

Let $R$ be a regular $F$-finite commutative ring of prime characteristic $p$, and set $q=p^e$ for $e\geq1$. For each ideal $I$ of $R$ there is a least ideal $J$ under inclusion such that $I\subseteq J^{[q]}$. This ideal is the **Frobenius root** $I^{[1/q]}$. Thus its own $q$th Frobenius power contains $I$, and it is contained in every ideal whose $q$th Frobenius power contains $I$. At $e=0$ the convention is $I^{[1]}=I$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../ideal.md)
- [Frobenius power of an ideal](bracket-power.md)

## Proof depends on

- [Frobenius powers commute with arbitrary intersections](intersections.md)

## Expansion

For an expansion, take the intersection of all candidate ideals and use preservation of that intersection by the Frobenius power; this establishes leastness, not just minimality.

## Related results

- [The symbolic power of a prime ideal](https://github.com/facebookresearch/atlas-lean/blob/6ad3f10ab014f0e1a3640e1126c5a621a31529c8/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/symbolic-power.md)
- [Ratliff–Rush closure of an ideal](https://github.com/facebookresearch/atlas-lean/blob/4b128f1d4e8bc1d11e222801d5533077a328f990/graph/roadmap/RingTheory/commutative-rings/products-and-powers-of-ideals/ratliff-rush-closure-and-ideal-powers/closure.md)

## Sources

- M. Blickle, M. Mustață and K. E. Smith, [*Discreteness and rationality of F-thresholds*](https://arxiv.org/pdf/math/0607660v2), arXiv:math/0607660v2 (1 May 2007), §2.1, Definition 2.2 and the immediately following well-definedness argument and order-zero convention, p. 4.
