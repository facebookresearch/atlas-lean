# Colliot-Thélène–Sansuc–Swinnerton-Dyer theorem for Châtelet surfaces

For every smooth projective Châtelet surface $X$ over a number field $K$, rational points are dense in the Brauer–Manin set $X(\mathbb{A}_K)^{\operatorname{Br}}$, so the Brauer–Manin obstruction is the only obstruction to both the Hasse principle and weak approximation.

**Theorem (Colliot-Thélène–Sansuc–Swinnerton-Dyer, 1987).** Let $K$ be a number field, let $a \in K^\times \setminus (K^\times)^2$, and let $P(t) \in K[t]$ be a separable polynomial of degree $3$ or $4$. Let $X$ be a smooth projective model over $K$ of the affine **Châtelet surface**

$$
y^2 - a z^2 = P(t).
$$

Write $\operatorname{Br}_0(X)$ for the image of $\operatorname{Br}(K)$ in $\operatorname{Br}(X)$ and
$\operatorname{Br}_1(X)$ for the kernel of restriction to an algebraic closure of $K$.
The closure below is taken in the product topology on $X(\mathbb A_K)=\prod_v X(K_v)$,
where $v$ runs over all places of $K$ and $K_v$ denotes the completion at $v$. Then:

1. $\operatorname{Br}(X) = \operatorname{Br}_1(X)$ and $\operatorname{Br}(X)/\operatorname{Br}_0(X)$ is a finite $2$-torsion group (trivial if $P$ is irreducible, and of order at most $4$ in general);
2. the diagonal image of $X(K)$ is dense in $X(\mathbb{A}_K)^{\operatorname{Br}}$:

    $$
    \overline{X(K)} = X(\mathbb{A}_K)^{\operatorname{Br}} = X(\mathbb{A}_K)^{\operatorname{Br}_1};
    $$

3. in particular, $X(K) \ne \emptyset$ if and only if $X(\mathbb{A}_K)^{\operatorname{Br}} \ne \emptyset$.

## Expansion

- Geometric rationality of the smooth projective model.
- Freeness and finite rank of the geometric Picard group of the conic bundle model.
- The description of universal torsors on this model in terms of intersections of two quadrics containing a pair of conjugate lines.
- The Hasse principle for the smooth loci of the intersections arising in this description.
- Weak approximation on the smooth loci of these intersections with a smooth rational point.
- Birational invariance of Brauer–Manin density among smooth projective models.

## Depends on

- [Châtelet surfaces over a number field](chatelet-surface.md)
- [Cohomological Brauer groups and the algebraic filtration](../hasse-principle-and-brauer-groups/cohomological-brauer-group-of-a-scheme.md)
- [Manin's Brauer–Manin pairing and Brauer–Manin set](brauer-manin-pairing.md)

## Proof depends on

- [Brauer quotients of Châtelet surfaces under field extension](chatelet-brauer-quotients.md)
- [Unramified Brauer group and birational invariance](../hasse-principle-and-brauer-groups/unramified-brauer-group-and-birational-invariance.md)
- [Global reciprocity and the Brauer–Manin inclusion](manin-reciprocity-inclusion.md)
- [Adelic images of universal torsors and the algebraic Brauer–Manin set](../descent-and-etale-brauer-manin/universal-torsor-images.md)
- [Hasse–Minkowski theorem over number fields](../../../quadratic-forms-sums-of-squares/hasse-minkowski/hasse-minkowski-over-number-fields.md)

## Sources

- Jean-Louis Colliot-Thélène, Jean-Jacques Sansuc, and Peter Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces, I*, Journal für die reine und angewandte Mathematik 373 (1987), 37–107, <https://doi.org/10.1515/crll.1987.373.37>.
- Jean-Louis Colliot-Thélène, Jean-Jacques Sansuc, and Peter Swinnerton-Dyer, *Intersections of two quadrics and Châtelet surfaces, II*, Journal für die reine und angewandte Mathematik 374 (1987), 72–168, <https://doi.org/10.1515/crll.1987.374.72>.
