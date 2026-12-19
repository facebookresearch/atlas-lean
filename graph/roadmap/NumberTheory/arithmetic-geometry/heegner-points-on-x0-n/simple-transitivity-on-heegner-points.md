# Galois and Atkin–Lehner action on Heegner points

Let $N \ge 1$ and let $K$ be an imaginary quadratic field of discriminant $D$, prime to $N$, odd, such that $D$ is a
square modulo $4N$ (so that every prime factor of $N$ splits in $K$), with class number $h$ and Hilbert class field
$H$. A **Heegner point of discriminant $D$** is a point $x = (E \to E')$ of $X_0(N)$, a cyclic $N$-isogeny, such
that $E$ and $E'$ both have complex multiplication by $\mathcal{O}_K$. Let $s$ be the number of distinct prime
factors of $N$ and $W \cong (\mathbb{Z}/2\mathbb{Z})^s$ the group of Atkin–Lehner involutions $w_d$ of $X_0(N)$,
$d \mid N$ with $(d, N/d) = 1$. Then there are exactly $2^s h$ Heegner points of discriminant $D$, all rational over
$H$, and the group $W \times \operatorname{Gal}(H/K)$ permutes them simply transitively.

For a discriminant of either parity, the consequence that the Heegner point needs is
[its independence of the ideal](independence-of-the-heegner-point-from-the-ideal.md).

## Depends on

- [Complex points of $X_0(N)$ as cyclic $N$-isogenies](complex-points-of-x0-n-as-cyclic-isogenies.md), for the moduli description of $X_0(N)$
- [Hilbert class field of a number field](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md), for $H$
- [The Atkin–Lehner group on cyclic isogenies](atkin-lehner-group-on-cyclic-isogenies.md), for the automorphisms $w_d$ and their group $W$

## Proof depends on

- [Decomposition of rational primes in a quadratic field](../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md), for the splitting criterion at primes dividing $N$
- [Ideal pairs for Heegner points](ideal-pairs-for-heegner-points.md), for the bijection and count
- [Galois orbits and prime choices for Heegner points](galois-orbits-and-prime-choices-for-heegner-points.md), for rationality, translation within a fixed ideal and the action on the prime choices

## Expansion

Use the prime choices to determine the exact divisor and the class group action to determine the Galois element. The formal count and simple transitivity argument remain to be supplied.

## Sources

- B. H. Gross and D. B. Zagier, [*Heegner points and derivatives of $L$-series*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01388809/fulltext.pdf), Invent. Math. 84 (1986), 225–320, Chapter I, §1, p. 226, §2, (2.2) and the following paragraph, and §3, p. 227; Chapter II, §1, pp. 235–236, especially (ii) on p. 236.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf), CBMS Regional Conference Series in Mathematics 101, AMS, 2004, Theorem 3.7, p. 34 of the author’s version, for Shimura reciprocity after modular parametrization.
