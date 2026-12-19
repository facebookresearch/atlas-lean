# Smirnov-Werner critical exponents for two-dimensional percolation

For critical site percolation on the triangular lattice, the one-arm and multi-arm exponents take the explicit values predicted by conformal field theory.

**Theorem (Smirnov–Werner).** Consider site percolation on the triangular lattice with parameter $p$, with $p_c=\tfrac12$. As $n\to\infty$, at $p=\tfrac12$,

$$\Pr\bigl(0\leftrightarrow\partial B(n)\bigr)=n^{-5/48+o(1)},$$

(the one-arm exponent, Lawler–Schramm–Werner), and for each $j\ge2$ there is $r_j$ such that the probability of $j$ disjoint arms, not all of the same colour, from the boundary of the ball of radius $r_j$ to distance $n$ is $n^{-(j^2-1)/12+o(1)}$ (the polychromatic arm exponents, Smirnov–Werner). Consequently, as $p\downarrow\tfrac12$, $\theta(p)=(p-\tfrac12)^{5/36+o(1)}$, and the correlation length satisfies $L(p)=|p-\tfrac12|^{-4/3+o(1)}$.

## Expansion

Use convergence of the exploration interface to chordal SLE_6 and its locality to compute arm probabilities in the continuum via SLE_6 exponents derived from the Loewner equation. Transfer continuum exponents to the lattice by quasi-multiplicativity of arm probabilities, which follows from RSW. Combine with Kesten's scaling relations to obtain the near-critical exponents.

## Depends on

- [Critical site percolation on the triangular lattice and exploration interface](../conformal-invariance-of-percolation/critical-site-percolation-triangular-lattice.md)
- [Convergence of the critical percolation exploration interface to $\mathrm{SLE}_6$](../conformal-invariance-of-percolation/percolation-interface-convergence-to-sle6.md)

## Proof depends on

- [Convergence of the critical percolation exploration interface to $\mathrm{SLE}_6$](../conformal-invariance-of-percolation/percolation-interface-convergence-to-sle6.md)
- [Locality of $\mathrm{SLE}_6$](../schramm-loewner-evolution/sle6-locality.md)
- [Kesten's scaling relations for two-dimensional percolation](kesten-scaling-relations.md)

## Sources

- S. Smirnov and W. Werner, Critical exponents for two-dimensional percolation, Mathematical Research Letters 8 (2001), 729-744, <https://doi.org/10.4310/MRL.2001.v8.n6.a4>.
- G. F. Lawler, O. Schramm and W. Werner, One-arm exponent for critical 2D percolation, Electronic Journal of Probability 7 (2002), paper 2, <https://doi.org/10.1214/EJP.v7-101>.
