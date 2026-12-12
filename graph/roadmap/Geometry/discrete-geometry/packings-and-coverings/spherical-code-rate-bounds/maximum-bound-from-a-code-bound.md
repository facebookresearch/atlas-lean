# From a bound on every code to a bound on the maximum

Fix a real cutoff $s$ with $0<s<1$, a dimension $n$, and a real $B$. Suppose every [admissible spherical code](is-spherical-code.md) $C$ with cutoff $s$ in dimension $n$ satisfies $|C|<2^{Bn}$. Then the [spherical code maximum](spherical-code-maximum.md) satisfies

$$
M(n,s)\le 2^{Bn},
$$

where $M(n,s)$ is converted to a real before the comparison, as on the page that defines it.

The quantifiers: the hypothesis is over every finite set $C$ of unit vectors in $\mathbb R^n$ any two distinct of which have inner product at most $s$; the conclusion is a single inequality between reals, for that $n$ and that $B$.

## Depends on

- [Admissible spherical codes](is-spherical-code.md)
- [Spherical code cardinality supremum](spherical-code-maximum.md)
- [Finiteness of the spherical code maximum](spherical-code-maximum-lt-top.md)

## Proof

- By [the finiteness of the spherical code maximum](spherical-code-maximum-lt-top.md), $M(n,s)$ is finite for $0<s<1$, so it is a natural number and the comparison is between reals.
- By [the attainment of the maximum](exists-card-eq-spherical-code-maximum.md), there is an admissible code $C$ with cutoff $s$ in dimension $n$ whose cardinality is $M(n,s)$.
- The hypothesis applied to that code gives $M(n,s)<2^{Bn}$, hence $M(n,s)\le2^{Bn}$.

## Sources

- The statement is the passage from a bound on every code to a bound on their supremum; it is settled by the attainment of the supremum, [Spherical code cardinality supremum](spherical-code-maximum.md) and [Finiteness of the spherical code maximum](spherical-code-maximum-lt-top.md), which this folder states on their own sources.
