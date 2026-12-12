# Homomorphism density inequalities

Decision problems for linear and polynomial inequalities between homomorphism densities of graphs, kernels and tournaments.

The graph case proceeds from a discrete polynomial sign test to an inequality between graph densities. The edge–triangle bound identifies the relevant grid; the penalty polynomial and the quantum graph transfer the sign test without introducing new counterexamples.

- [Undecidability of polynomial nonnegativity on the reciprocal grid](reciprocal-grid-nonnegativity.md)
- [Bollobás's piecewise-linear bound for triangle density](bollobas-triangle-density-bound.md)
- [A penalty polynomial for the edge–triangle region](edge-triangle-penalty-polynomial.md)
- [Encoding a polynomial by a quantum graph](polynomial-quantum-graph-encoding.md)
- [Undecidability of linear graph homomorphism density inequalities](linear-graph-density-undecidability.md)
- [Validity of linear inequalities in digraph homomorphism densities for tournaments is undecidable](validity-of-tournament-density-inequalities.md)

The kernel case uses ratios of even necklace densities to keep the sign test valid for kernels with negative weights. Boolean step graphons still approximate every tuple of reciprocal points needed for a negative witness.

- [The region bounded by reciprocal parabola secants](reciprocal-parabola-region.md)
- [Second and third power sums of probability sequences](probability-power-sum-region.md)
- [Necklace densities as eigenvalue power sums](necklace-density-power-sums.md)
- [Boolean graphons approximate independent necklace ratios](boolean-necklace-ratio-limits.md)
- [Convex hull of the joint necklace density profile](necklace-profile-convex-hull.md)
- [A penalty polynomial for the reciprocal parabola region](reciprocal-parabola-penalty.md)
- [Encoding a reciprocal-grid sign test by kernel densities](reciprocal-grid-kernel-density-encoding.md)
- [Undecidability of linear kernel homomorphism density inequalities](linear-kernel-density-undecidability.md)

## Sums-of-squares certificates for kernels

[Blekherman, Raymond and Wei, Corollary 1.4 and its proof](https://doi.org/10.1017/fms.2024.19) (pp. 3, 12) give, for each of the two classes of all kernels and kernels bounded in absolute value by $1$, a quantum graph $f$ whose density is nonnegative throughout the class but has no certificate $gf=h$ with $g$ a nonzero sum of squares of labeled quantum graphs and $h$ also a sum of such squares. The nonzero condition matters: the printed formulation leaves it implicit, but $g=h=0$ would otherwise satisfy the identity for every $f$.

The same paper gives a negative answer to Lovász's Problem 21 (stated there as Problem 1.2, p. 3): there is a quantum graph $f$ with $t(f,W)\ge 0$ for every kernel $W$ for which no sums of squares $g,h$ of labeled quantum graphs satisfy $f+gf=h$.
