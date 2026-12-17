# Exotic smooth structure on R^4 from Rasmussen's s-invariant

There exists a smooth four-manifold homeomorphic to $\mathbb{R}^4$ that is not diffeomorphic to standard $\mathbb{R}^4$, deduced from Freedman's topological sliceness theorem and a combinatorial smooth-sliceness obstruction from Rasmussen's $s$-invariant.

**Theorem (Existence of an exotic $\mathbb{R}^4$; Gompf-Stipsicz 1999, Section 9.4; Turner 2017, Lecture Four, Section 3).** There exists a smooth $4$-manifold $R$ that is homeomorphic to $\mathbb{R}^4$ yet admits no diffeomorphism to $\mathbb{R}^4$ with its standard smooth structure.

Given any smooth knot $K \subset S^3$ that is topologically slice in $B^4$ yet not smoothly slice (for instance, the positive untwisted Whitehead double $\operatorname{Wh}^+(T_{2,3})$, which has $\Delta(t) = 1$ and is strongly quasipositive by Rudolph 1993 so $s(\operatorname{Wh}^+(T_{2,3})) = 2$ via the slice-Bennequin equality, or the Conway knot $11n34$ via Piccirillo's trace-equivalence bridge), a standard topological $4$-manifold construction turns the topological slice disk into an exotic smooth $\mathbb{R}^4$ without invoking gauge theory.

## Depends on

- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [A topologically slice knot that is not smoothly slice](../slice-knots/exists-topologically-slice-not-smoothly.md)
- [Topologically slice (smooth knot version)](../knots-links-and-ambient-isotopy/topologically-slice.md)
- [Smoothly slice (smooth knot version)](../knots-links-and-ambient-isotopy/smoothly-slice.md)

## Proof depends on


- [Rasmussen's slice-genus bound](rasmussen-slice-genus-bound.md)
- [Combinatorial slice-Bennequin inequality via Rasmussen's s-invariant](slice-bennequin-inequality.md)
- [Piccirillo's trace-equivalence bridge from Rasmussen's s-invariant to the Conway knot](piccirillo-conway-knot-rasmussen-bridge.md)
- [A topologically slice knot that is not smoothly slice](../slice-knots/exists-topologically-slice-not-smoothly.md)
- [Positive untwisted Whitehead double](positive-untwisted-whitehead-double.md)
- [Alexander polynomial of a positive untwisted Whitehead double](untwisted-double-alexander-polynomial.md)
- [A seven-strand band braid for the positive untwisted Whitehead double of the trefoil](whitehead-double-trefoil-band-braid.md)
- [Rasmussen's invariant for a quasipositive braid closure](rasmussen-quasipositive-braid-equality.md)

## Expansion

1. Freedman's topological sliceness theorem: prove that every smooth knot $K\subset S^3$ with $\Delta_K(t)=1$ bounds a properly embedded topologically locally flat disk in $B^4$.
2. For the concrete smooth obstruction, use the positive untwisted Whitehead double of the right-handed trefoil. Its Alexander polynomial is $1$, and its explicit braid has eight positive bands on seven strands. The quasipositive braid equality gives $s=8-7+1=2$, and Rasmussen's slice-genus bound excludes a smooth slice disk. The Conway-knot route via Piccirillo's trace-equivalence bridge is an alternative, not a prerequisite for this witness.
3. Freedman–Gompf construction (Gompf–Stipsicz, Section 9.4): starting from an arbitrary topologically slice but not smoothly slice knot and a locally flat slice disk, construct a smooth four-manifold $R$ and establish both that $R$ is homeomorphic to $\mathbb{R}^4$ and that it is not diffeomorphic to standard $\mathbb{R}^4$.

## Sources

- R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Amer. Math. Soc. (1999), Chapter 9, Section 9.4, [doi:10.1090/gsm/020](https://doi.org/10.1090/gsm/020).
- M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982), no. 3, 357-453, [doi:10.4310/jdg/1214437136](https://doi.org/10.4310/jdg/1214437136).
- L. Rudolph, *Quasipositivity as an obstruction to sliceness*, Bull. Amer. Math. Soc. (N.S.) 29 (1993), no. 1, 51-59, [doi:10.1090/S0273-0979-1993-00397-5](https://doi.org/10.1090/S0273-0979-1993-00397-5).
- A. Shumakovitch, *Rasmussen invariant, slice-Bennequin inequality, and sliceness of knots*, J. Knot Theory Ramifications 16 (2007), no. 10, 1403-1412, [doi:10.1142/S0218216507005889](https://doi.org/10.1142/S0218216507005889).
- P. Turner, *Five lectures on Khovanov homology*, J. Knot Theory Ramifications 26 (2017), no. 3, 1741009, Lecture Four, Section 3, [doi:10.1142/S0218216517410097](https://doi.org/10.1142/S0218216517410097).
