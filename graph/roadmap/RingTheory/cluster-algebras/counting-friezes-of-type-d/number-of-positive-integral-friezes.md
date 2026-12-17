# Counting positive integral friezes of type $D_n$

Fix an integer $n\ge 4$. Let $\mathcal A(D_n)$ be the coefficient-free cluster algebra of Dynkin type $D_n$. A **frieze** is a ring homomorphism $\varphi:\mathcal A(D_n)\to\mathbb Z$ such that $\varphi(x)>0$ for every cluster variable $x$.

For each positive integer $m$, write $\tau(m)$ for the number of its positive divisors. The number of friezes of type $D_n$ is

$$
\sum_{m=1}^{n}\tau(m)\binom{2n-m-1}{n-m}.
$$

This counts all such homomorphisms. It does not require a cluster whose variables all map to $1$.

## Depends on

- [Seed mutation without frozen variables](../seed-mutation-and-the-laurent-phenomenon/seed-mutation.md) and [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md): positivity is tested on variables from every seed, not just the initial one.
- Fontaine–Plamondon, §1 (arXiv v3, p. 1), for friezes of a Dynkin cluster algebra; here the diagram is $D_n$. In their punctured-polygon description the boundary arcs have weight $1$ (§3.1, pp. 4–5).
- [Undergraduate ring theory: a reading guide](../../commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for ring homomorphisms preserving addition, multiplication and the identity.
- [The complex-exponent divisor sum at exponent zero counts divisors](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/divisor-power-sums/sigma-r-zero-apply.md) and [Number of fixed-cardinality subsets](../../../SetTheory/finite-sets/card-powerset-card.md), for the divisor count and the binomial coefficient in the summand.

## Proof depends on

- Schiffler’s model, as recalled by Fontaine–Plamondon in §3.1, Theorem 3.1 (v3, pp. 3–4), identifies cluster variables with tagged arcs in a once-punctured $n$-gon.
- Proposition 3.2 (v3, p. 5) selects a unique tagged triangulation from a frieze. In the ordinary spoke case the common weight on the $m$ spokes can be any positive divisor of $m$. The paired radii with opposite tags and weight $1$ give the one-spoke case after the conversion in §3.3.
- Theorem 3.6 (v3, pp. 8–9) counts triangulations with $m$ spokes. Its binomial coefficient has lower index $n-1$, equivalently $n-m$.

## Expansion

Group the friezes by the spoke count of their selected triangulation. The proof of Theorem 3.9 multiplies the number of triangulations in each group by the number of allowed divisor choices, then sums over $m$.

## Sources

- B. Fontaine and P.-G. Plamondon, [*Counting friezes in type $D_n$*](https://doi.org/10.1007/s10801-016-0675-9), *Journal of Algebraic Combinatorics* **44** (2016), no. 2, 433–445. Locators refer to [arXiv:1409.3698v3](https://arxiv.org/pdf/1409.3698v3): §1, p. 1, gives the ring-map definition; Theorem 1.1 on p. 2 is proved as Theorem 3.9 on p. 9, with $n\ge 4$ fixed in §3.1 on p. 3.
