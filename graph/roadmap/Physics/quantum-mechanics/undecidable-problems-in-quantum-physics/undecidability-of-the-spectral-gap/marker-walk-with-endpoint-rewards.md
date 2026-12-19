# Energy of a legal walk with a reward at each right marker

On the open three-symbol chain of length $N\ge3$, form $H'$ from $H=W+P+B$ by adding half the projector onto $M$ at each site and subtracting the projector onto $FM$ at every bond. Fix a properly bounded signature $s$ with no adjacent markers and with interior widths $w_1,\ldots,w_k$.

The legal subspace in this sector is invariant under $H'$. Its lowest energy $E$ satisfies

$$
-\sum_{i=1}^k 2^{-w_i}\ \le\ E+\tfrac72\ \le\ -\sum_{i=1}^k 4^{-w_i}.
$$

Every other eigenvalue there is at least $E+1/2$.

## Depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Local moves and penalties of the three-symbol marker walk](three-symbol-marker-walk.md)
- [Ground Energy](ground-energy.md)
- [Energy Levels](energy-levels.md)

## Proof depends on

- [Path factors of a bounded marker walk](legal-marker-walk-grid.md)
- [Path Laplacian with a bonus at the last vertex](endpoint-bonus-path.md)
- [One negative level of the endpoint-bonus path](unique-negative-path-level.md)
- [Lower bound on the endpoint-bonus energy](lower-bound-for-marker-path.md)
- [Upper bound on the endpoint-bonus energy](upper-bound-for-marker-path.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §IV.D, Lemma 5, pp. 9–10, and Theorem 10(3), p. 12.
