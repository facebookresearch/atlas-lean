# Convex combinations of decrement images force containment

Fix $0<\lambda<1/4$ and $z=(z_1,z_2)\in I_\lambda\times(0,1)$. Let $T$ be a finite or countably infinite subset of $(a_\lambda,z_1)\times(0,1)$. Suppose that for every $v\in T\setminus A(z)$ there are nonnegative weights $\kappa_v(t)$ indexed by $t\in T$ such that $\sum_{t\in T}\kappa_v(t)=1$ and $\mathrm{Dec}(v)=\sum_{t\in T}\kappa_v(t)t$. The vector sum is taken coordinatewise and converges absolutely because $T$ is bounded. Then $T\subseteq A(z)$.

## Depends on

- [Geometry of the PCTL counter maps](pctl-counter-map-geometry.md)
- [Convex region bounded by the counter orbit](pctl-counter-convex-region.md)

## Proof depends on

- [Points below the counter orbit lie on decrement segments](pctl-counter-decrement-segment.md)

## Sources

- M. Chodil and A. Kučera, "The Satisfiability and Validity Problems for Probabilistic Computational Tree Logic are Highly Undecidable", ICALP 2025, doi:10.4230/LIPIcs.ICALP.2025.151, arXiv:2504.19207v2, Section 4, Theorem 5 and the paragraph immediately following it.
