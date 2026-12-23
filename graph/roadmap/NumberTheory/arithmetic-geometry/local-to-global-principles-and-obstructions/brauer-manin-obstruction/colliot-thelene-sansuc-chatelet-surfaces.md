# Colliot-Thélène–Sansuc–Swinnerton-Dyer theorem for Châtelet surfaces

For every smooth projective Châtelet surface $X$ over a number field $K$, rational points are dense in the Brauer–Manin set $X(\mathbb{A}_K)^{\operatorname{Br}}$, so the Brauer–Manin obstruction is the only obstruction to both the Hasse principle and weak approximation.

**Theorem (Colliot-Thélène–Sansuc–Swinnerton-Dyer, 1987).** Let $K$ be a number field, let $a \in K^\times \setminus (K^\times)^2$, and let $P(t) \in K[t]$ be a separable polynomial of degree $3$ or $4$. Let $X$ be a smooth projective model over $K$ of the affine **Châtelet surface**

$$
y^2 - a z^2 = P(t).
$$

Then:

1. $\operatorname{Br}(X) = \operatorname{Br}_1(X)$ and $\operatorname{Br}(X)/\operatorname{Br}_0(X)$ is a finite $2$-torsion group (trivial if $P$ is irreducible, and of order at most $4$ in general);
2. the diagonal image of $X(K)$ is dense in $X(\mathbb{A}_K)^{\operatorname{Br}}$:

$$
\overline{X(K)} = X(\mathbb{A}_K)^{\operatorname{Br}} = X(\mathbb{A}_K)^{\operatorname{Br}_1};
$$

3. in particular, $X(K) \ne \emptyset$ if and only if $X(\mathbb{A}_K)^{\operatorname{Br}} \ne \emptyset$.

## Expansion

This landmark result proved the Hasse principle and weak approximation modulo Brauer–Manin for Châtelet surfaces by reducing via descent to complete intersections of two quadrics. A complete expansion requires:

- computation of $\operatorname{Pic}(\overline{X})$ and $H^1(K, \operatorname{Pic}(\overline{X}))$ for conic bundles with at most $4$ degenerate geometric fibers;
- explicit equations of the universal torsors of Châtelet surfaces as open subsets of intersections of two quadrics in $\mathbb{P}^n$ ($n \ge 5$) containing a pair of conjugate lines;
- the Hasse principle and weak approximation for such intersections of two quadrics (Colliot-Thélène–Sansuc–Swinnerton-Dyer 1987, Parts I and II).

## Depends on

- [Global reciprocity and the Brauer–Manin inclusion](manin-reciprocity-inclusion.md)
- [Hochschild–Serre algebraic Brauer isomorphism](../hasse-principle-and-brauer-groups/hochschild-serre-algebraic-brauer-isomorphism.md)
- [Hasse–Minkowski theorem over number fields](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-over-number-fields.md)

## Proof depends on

- [Global reciprocity and the Brauer–Manin inclusion](manin-reciprocity-inclusion.md)
- [Hasse–Minkowski theorem over number fields](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-over-number-fields.md)

## Sources

- Jean-Louis Colliot-Thélène, Jean-Jacques Sansuc, and Peter Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces, I*, Journal für die reine und angewandte Mathematik 373 (1987), 37–107, <https://doi.org/10.1515/crll.1987.373.37>.
- Jean-Louis Colliot-Thélène, Jean-Jacques Sansuc, and Peter Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces, II*, Journal für die reine und angewandte Mathematik 374 (1987), 72–168, <https://doi.org/10.1515/crll.1987.374.72>.
