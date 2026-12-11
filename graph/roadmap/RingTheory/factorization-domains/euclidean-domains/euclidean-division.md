# A natural-number Euclidean function on an integral domain

Let $R$ be a commutative integral domain. A Euclidean function in the classical, multiplicatively monotone convention assigns an integer $d(a)\geq0$ to each $a\ne0$. It has two properties:

- For nonzero $a,b$, one has $d(ab)\geq d(a)$.
- For $x\in R$ and $b\ne0$, some $q\in R$ makes $r=x-bq$ either zero or a nonzero element with $d(r)<d(b)$.

A domain admitting such a function is called Euclidean in this sense.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../Algebra/rings-and-fields/domain.md)
- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)

## Remarks

Judson and Conrad's Definition 1.1 use both conditions. Conrad's Definition 1.2 requires the division condition only. The pinned [EuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L74 "EuclideanDomain") instead records quotient and remainder operations and a well-founded relation on the entire ring. It requires $bq+r=x$, a zero quotient on division by zero, $r\prec b$ for nonzero $b$, and $ab\not\prec a$ for nonzero $b$. It does not return a natural-number-valued function.

## Sources

- Keith Conrad, [*Remarks about Euclidean Domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), Definitions 1.1–1.2, p. 1, for natural-number-valued Euclidean functions: Definition 1.1 includes monotonicity under nonzero multiplication; Definition 1.2 requires division with a smaller remainder but not that monotonicity.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, definition in the Euclidean domains subsection](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L750-L776).
- Comparison with the pinned formal structure: [EuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L74 "EuclideanDomain").
