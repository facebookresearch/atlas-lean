# Euclidean division makes all ideals principal

Let $R$ be a classical Euclidean domain in the sense of [A natural-number Euclidean function on an integral domain](euclidean-division.md). Every ideal $I$ of $R$ has a generator $d\in R$, so

$$
I=(d)=\{rd:r\in R\}.
$$

This includes $I=(0)$.

## Remarks

In [EuclideanDomain.instIsPrincipalIdealRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L286 "EuclideanDomain.instIsPrincipalIdealRing") the division structure may use a well-founded relation rather than a natural-number function.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, theorem following the Gaussian-integer example (classical Euclidean function)](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L856-L875).
- Pinned formal statement: [EuclideanDomain.instIsPrincipalIdealRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L286 "EuclideanDomain.instIsPrincipalIdealRing").
