# Euclidean division makes all ideals principal

Let $R$ be a Euclidean domain, with remainder decrease measured by its well-founded
relation. For every ideal $I$ of $R$ there is an element $d\in R$ such that

$$
I=(d)=\{rd:r\in R\}.
$$

This includes $I=(0)$.

## Sources

- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, theorem following the Gaussian-integer example (classical Euclidean function)](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L856-L875).
- Pinned formal statement: [EuclideanDomain.instIsPrincipalIdealRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L286 "EuclideanDomain.instIsPrincipalIdealRing").
