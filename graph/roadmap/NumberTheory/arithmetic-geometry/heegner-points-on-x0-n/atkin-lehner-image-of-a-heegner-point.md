# Atkin–Lehner image of a Heegner point

Let $K \subset \mathbb{C}$ be an imaginary quadratic field, $N \ge 1$ an integer all of whose prime factors split in $K$, and
$\mathcal{N}$ an ideal of $\mathcal{O}_K$ with $\mathcal{O}_K/\mathcal{N} \cong \mathbb{Z}/N\mathbb{Z}$. Let $d \ge 1$ be a divisor of $N$
with $\gcd(d, N/d) = 1$. For a nonzero fractional ideal $\mathfrak{a}$ of $K$ and an ideal $\mathcal{M}$ of $\mathcal{O}_K$ with quotient
$\mathbb{Z}/N\mathbb{Z}$, let $P(\mathfrak{a}, \mathcal{M}) \in X_0(N)(\mathbb{C})$ be the [point of the pair](complex-points-of-x0-n-as-cyclic-isogenies.md) of the
curve $\mathbb{C}/\mathfrak{a}$ and its cyclic subgroup $\mathfrak{a}\mathcal{M}^{-1}/\mathfrak{a}$ of order $N$. Let $\mathcal{N}_d = \mathcal{N} + d\mathcal{O}_K$ and $\mathcal{N}_{N/d} = \mathcal{N} + (N/d)\mathcal{O}_K$, and let
$w_d$ be the [Atkin–Lehner involution](atkin-lehner-involutions-on-cyclic-isogenies.md) of $X_0(N)$. Then
$\bar{\mathcal{N}}_d\,\mathcal{N}_{N/d}$ is again an ideal with quotient $\mathbb{Z}/N\mathbb{Z}$, and for every nonzero fractional
ideal $\mathfrak{a}$ of $K$

$$w_d\bigl(P(\mathfrak{a}, \mathcal{N})\bigr) = P\bigl(\mathfrak{a}\,\mathcal{N}_d^{-1},\ \bar{\mathcal{N}}_d\,\mathcal{N}_{N/d}\bigr).$$

## Expansion

A good expansion compares the formula with Chapter II, §1, p. 235 of the source below, and then states:

- the subgroup of order $d$ of $\mathfrak{a}\mathcal{N}^{-1}/\mathfrak{a}$ is $\mathfrak{a}\mathcal{N}_d^{-1}/\mathfrak{a}$;
- the points of order dividing $d$ of $\mathbb{C}/\mathfrak{a}$ are $d^{-1}\mathfrak{a}/\mathfrak{a}$, and
  $d^{-1}\mathfrak{a} + \mathfrak{a}\mathcal{N}^{-1} = \mathfrak{a}\mathcal{N}_d^{-1}(\bar{\mathcal{N}}_d\,\mathcal{N}_{N/d})^{-1}$.

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md), for the point of a pair
- [Atkin–Lehner involutions of $X_0(N)$ on cyclic isogenies](atkin-lehner-involutions-on-cyclic-isogenies.md), for $w_d$

## Proof depends on

- [Ideals with quotient $\mathbb{Z}/N\mathbb{Z}$ when the prime factors of $N$ split](ideals-with-cyclic-quotient-of-order-n.md), for the factorisation of $\mathcal{N}$

## Sources

The formula is derived here, for every discriminant, from the description of $w_d$ on cyclic isogenies. The reference is given for the involutions
and for comparison.

- B. H. Gross and D. B. Zagier, *Heegner points and derivatives of $L$-series*, Invent. Math. 84 (1986), 225–320,
  Chapter I, §2, (2.2), p. 227, and Chapter II, §1, p. 235 (not read; unverified): the involutions $w_d$, and their effect on a Heegner point
  for an odd discriminant prime to $N$.
