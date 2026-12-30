# Local rules on a Baumslag–Solitar group that follow orbits of rational affine maps

Let $m,n\ge1$ and $G=BS(m,n)=\langle a,b\mid a^mb=ba^n\rangle$. Let $f_i(x)=M_ix+b_i$, $1\le i\le r$, be rational affine maps of $\mathbb R^2$ and let $U_1,\dots,U_r$ be pairwise disjoint closed unit squares with integer corners, that is, an instance of [the mortality problem of rational piecewise-affine maps](mortality-of-rational-piecewise-affine-maps-is-undecidable.md). Write $E_i\subset\mathbb Z^2$ for the set of the four corners of $U_i$.

For a finite set $C\subset\mathbb Q^2$ let $X_C$ be the set of all triples of maps $i:G\to\{1,\dots,r\}$, $\ell:G\to\mathbb Z^2$, $c:G\to C$ such that for every $g\in G$:

1. $i(ga)=i(g)$ and $\ell(g)\in E_{i(g)}$;
2. with $i=i(g)$,

    $$
    c(g)+\frac1m\,M_i\sum_{j=0}^{m-1}\ell(ga^j)+b_i=\frac1n\sum_{j=0}^{n-1}\ell(gba^j)+c(ga^m).
    $$

These conditions are finitely many local rules for the finite alphabet of triples $(i,\ell,c)$. From the instance one can compute a finite set $C$ such that $X_C\ne\emptyset$ if and only if the instance has an immortal point.

## Depends on

- [Mortality of rational piecewise-affine maps is undecidable](mortality-of-rational-piecewise-affine-maps-is-undecidable.md)
- [Baumslag–Solitar group](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/baumslag-solitar-group.md)

## Proof depends on

- [Real coordinates along the lines of a Baumslag–Solitar group](real-coordinates-on-baumslag-solitar-groups.md)

## Expansion

Compare the rules with the tiles in the cited sections, which may use other carries. The listed prerequisite and compactness of the squares suffice for the proof.

## Sources

- N. Aubrun and J. Kari, "Tiling problems on Baumslag-Solitar groups", in *Machines, Computations and Universality (MCU 2013)*, Electronic Proceedings in Theoretical Computer Science 128, pp. 35–46, 2013, doi:10.4204/EPTCS.128.12; in the numbering of arXiv:1309.1266v1, Theorem 8 and Theorem 9 with their proofs, Sections 3 and 4 (not read; unverified), for the encoding of points of the plane by averages of labels.
- The rules in this form and the equivalence are derived here.
