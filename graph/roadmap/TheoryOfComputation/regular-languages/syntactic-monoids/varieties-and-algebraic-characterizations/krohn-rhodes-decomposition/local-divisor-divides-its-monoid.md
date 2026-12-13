# A local divisor divides its monoid

Let $M$ be a monoid, $c \in M$, and $M_c$ the [local divisor of $M$ at $c$](local-divisor-of-a-monoid.md).

1. The set $M' = \{m \in M : mc \in cM\}$ is a submonoid of $M$, and $m \mapsto mc$ is a surjective monoid homomorphism from $M'$ onto $(cM \cap Mc, \circ, c)$. Hence $(cM \cap Mc, \circ, c)$ and its submonoid $M_c$ [divide](transformation-monoids-and-strong-division.md) $M$.
2. If $c$ is not a unit of $M$, that is, has no two-sided inverse, then $1 \notin cM \cap Mc$. So if moreover $M$ is finite, then $|M_c| < |M|$.

## Depends on

- [Local divisor of a monoid](local-divisor-of-a-monoid.md)
- [Transformation monoids, wreath products and strong division](transformation-monoids-and-strong-division.md)

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77, <https://doi.org/10.3233/FI-2012-669>, cited by the numbering of the authors' version arXiv:1111.1585v1, <https://arxiv.org/abs/1111.1585v1>: Section 2.5 (the submonoid $M'$, the surjective homomorphism $m \mapsto mc$, and $1 \notin cM \cap Mc$ for a non-unit $c$) and the proof of Corollary 3.2 ($|M_c| < |M|$ for a non-unit $c$ of a finite monoid).
