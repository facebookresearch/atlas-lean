# Movie representations and the Carter-Saito movie-move theorem

Every smooth link cobordism in $\mathbb{R}^3 \times [0, 1]$ is represented by a finite movie of planar link diagrams, and two movies represent isotopic cobordisms rel boundary if and only if they are related by planar/time isotopy and the fifteen Carter-Saito movie moves.

A *movie* $M = (D_0, D_1, \dots, D_m)$ is a finite sequence of regular planar link diagrams such that each consecutive transition $D_{k-1} \to D_k$ is either a planar isotopy, a single Reidemeister move (R1, R2, or R3), or a single elementary Morse move (birth of a small circle, death of a small circle, or oriented saddle band move). Every smooth link cobordism $\Sigma : L_0 \to L_1$ in general position with respect to the projection $\mathbb{R}^3 \times [0,1] \to \mathbb{R}^2 \times [0,1]$ and height $t$ determines a movie $M(\Sigma)$ by sampling regular time slices.

**Theorem (Carter-Saito 1993; Carter-Rieger-Saito 1997).** Two movies $M_1$ and $M_2$ between the same boundary diagrams represent smoothly isotopic link cobordisms in $\mathbb{R}^3 \times [0, 1]$ rel boundary if and only if $M_1$ can be transformed into $M_2$ by a finite sequence of:

1. planar isotopies of frames and time-ordering interchanges of moves supported in disjoint planar disks;
2. the fifteen local *Carter-Saito movie moves* MM1-MM15 (in Bar-Natan's numbering): ten reversible Reidemeister-only moves without Morse critical points (MM1-MM5 cancelling an R1, R2, or R3 move with its inverse, and MM6-MM10 forming circular Reidemeister loops including the Zamolodchikov tetrahedron move MM10), together with five moves involving Morse critical points (MM11-MM15: cup/cap-saddle cancellations and strand passes across births, deaths, and saddles).

## Depends on

- [Smooth link cobordisms and elementary Morse pieces](smooth-link-cobordism.md)
- [Reidemeister moves and Reidemeister's theorem](../combinatorial-link-polynomials/reidemeister-moves-and-theorem.md)

## Proof depends on

- [Smooth link cobordisms and elementary Morse pieces](smooth-link-cobordism.md)
- [Reidemeister moves and Reidemeister's theorem](../combinatorial-link-polynomials/reidemeister-moves-and-theorem.md)

## Expansion

Decompose into: (1) Roseman's theorem classifying ambient isotopies of knotted surfaces in $\mathbb{R}^4$ via seven local Roseman moves on generic broken surface diagrams in $\mathbb{R}^3$; (2) generic height-function perturbations on broken surface diagrams in $\mathbb{R}^2 \times [0, 1]$ recording critical points of double-point arcs, branch points, and triple points; (3) translation of the seven Roseman moves plus height-singularity bifurcations into the finite list of 15 Carter-Saito movie moves MM1-MM15; and (4) verification of the oriented variants of MM1-MM15.

## Sources

- J. S. Carter and M. Saito, *Reidemeister moves for surface isotopies and their interpretation as moves to movies*, J. Knot Theory Ramifications 2 (1993), no. 3, 251-284, Theorem 3.1, [doi:10.1142/S0218216593000167](https://doi.org/10.1142/S0218216593000167).
- J. S. Carter, J. H. Rieger, and M. Saito, *A combinatorial description of knotted surfaces and their isotopies*, Adv. Math. 127 (1997), no. 1, 1-51, Theorem 5.2, [doi:10.1006/aima.1997.1618](https://doi.org/10.1006/aima.1997.1618).
- J. S. Carter and M. Saito, *Knotted Surfaces and Their Diagrams*, Amer. Math. Soc. (1998), Chapter 2, [doi:10.1090/surv/055](https://doi.org/10.1090/surv/055).
