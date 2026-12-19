# Galois orbits and prime choices for Heegner points

Let $N\ge 1$ be an integer and $K\subset\mathbb C$ an imaginary quadratic field of odd discriminant $D$
prime to $N$ and a square modulo $4N$. Let $H$ be its Hilbert class field. Write a Heegner point of discriminant
$D$ on $X_0(N)$ in ideal coordinates $(\mathcal A,\mathfrak n)$, where $\mathcal A$ is the source ideal class in
the ideal class group $\mathrm{Cl}_K$ of $K$. With $\mathcal O_K$ its ring of integers, $\mathfrak n$ is a primitive ideal of norm $N$, that is, $\mathcal O_K/\mathfrak n\cong\mathbb Z/N\mathbb Z$.

The points are defined over $H$. The group $\operatorname{Gal}(H/K)$ acts by all translations of the class group
on $\mathcal A$, through an isomorphism $\operatorname{Gal}(H/K)\simeq\mathrm{Cl}_K$, leaving $\mathfrak n$ fixed.
For $d\mid N$ positive with $\gcd(d,N/d)=1$, the Atkin–Lehner map $w_d$ takes the point to a Heegner point
whose ideal of norm $N$ has the opposite choice of prime above each prime dividing $d$ and the same choice
at every other prime dividing $N$.

## Depends on

- [Ideal pairs for Heegner points](ideal-pairs-for-heegner-points.md), for the coordinates and the prime choices
- [The Atkin–Lehner group on cyclic isogenies](atkin-lehner-group-on-cyclic-isogenies.md), for $w_d$
- [Hilbert class field of a number field](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md), for $H$

## Proof depends on

- [Heegner points are rational over the Hilbert class field](rationality-of-heegner-points.md), for the case with source lattice $\mathcal O_K$
- [Main theorem of complex multiplication for elliptic curves](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for the action on elliptic curves with complex multiplication and on their torsion
- [Artin symbols act on the j-invariants of CM lattices](../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/artin-action-on-cm-j-invariants.md), for the source curve, not for the full level structure

## Expansion

Pass from complex multiplication on the source and its torsion to the cyclic isogeny, and track the two quotient subgroups defining $w_d$ at the primes of $N$.

## Sources

- B. H. Gross and D. B. Zagier, [*Heegner points and derivatives of $L$-series*](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01388809/fulltext.pdf), Invent. Math. 84 (1986), 225–320, Chapter I, §3, p. 227, for rationality, and Chapter II, §1, p. 235, below the ideal-pair correspondence, for the two actions.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf), CBMS Regional Conference Series in Mathematics 101, AMS, 2004, Theorem 3.7, p. 34 of the author’s version, for Shimura reciprocity after modular parametrization.
