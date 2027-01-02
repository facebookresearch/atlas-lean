# Vanishing squared influences of critical planar crossings

Fix $a,b>0$. Let $f_n$ be the indicator of an open left-to-right crossing at parameter $1/2$. In the square-lattice bond case use $R(\lfloor an\rfloor,\lfloor bn\rfloor)$ and sum over its bonds; in the triangular-lattice site case use the hexagons intersecting $[0,an]\times[0,bn]$ and sum over their sites. There exist constants $C,\kappa>0$ such that, for all sufficiently large $n$,

$$
\sum_x \operatorname{Inf}_x(f_n)^2 \le C n^{-\kappa}.
$$

## Depends on

- [Influence on an indicator is the pivotal probability](../../../Combinatorics/boolean-functions/osss-inequality-for-decision-trees/infl-indicator-eq-pivotal.md).
- [Left–right crossing event of a rectangle at the origin](../../percolation/crossings/rectangle-crossings-on-the-square-lattice/horizontal-crossing-event.md).
- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md).
- [Critical site percolation on the triangular lattice and exploration interface](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-triangular-lattice.md).

## Proof depends on

- [Arm bounds for pivotal coordinates of planar crossings](pivotal-arm-bounds-for-planar-crossings.md).
- [Four-arm upper bound for critical square-lattice bond percolation](square-lattice-four-arm-power-bound.md).
- [Russo–Seymour–Welsh theorem, lower bound](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/rsw-box-crossing-lower.md).

## Proof

For triangular-lattice site percolation, take $0<\delta<1/4$. The full-plane four-arm bound, half-plane three-arm bound, and quarter-plane two-arm bound in (VI.2) give a uniform influence bound of order $n^{-5/4+\delta}$ through the three factors of the pivotal estimate. There are $O(n^2)$ sites, hence the sum is $O(n^{-1/2+2\delta})$. The side and corner bounds are needed for uniformity at the boundary.

For square-lattice bond percolation, use (VI.6) and the half-plane three-arm estimate to bound the half-plane factor by a constant times the corresponding four-arm probability. Quasi-multiplicativity combines it with the inner four-arm factor. The quarter-plane two-arm upper bound (VI.4) then gives $\operatorname{Inf}_e(f_n)\le C(s/n)\alpha_4(1,s)$, with $s$ the corner scale in the pivotal bound. Here $C$ may depend on both $a$ and $b$, since the outer scale $\min(a,b)\,n$ of that bound is rescaled to $n$. There are $O(2^{2k})$ edges at scales $s$ of order $2^k$. The dyadic sum (VI.8) is bounded by a constant times $n^{-2}\sum_{2^k\lesssim n}2^{4k}\alpha_4(1,2^k)^2$. Using the four-arm upper bound with $0<\eta<1$ (decreasing $\eta$ if needed) yields $O(n^{-2\eta})$.

## Expansion

State the triangular full-plane four-arm and quarter-plane two-arm estimates of (VI.2), keeping their lattice-specific hypotheses, and the half-plane three-arm estimate for both lattices (Proposition VI.1). For the square lattice, separate the quarter-plane upper bound (VI.4), the five-arm comparison (Theorem VI.4, Proposition VI.1 and (VI.6)), and four-arm quasi-multiplicativity (Proposition II.3). State the corresponding triangular box-crossing input in its critical site model; the [box-crossing transport lemma](../../percolation/crossings/box-crossing-property-for-positively-associated/transferring-the-box-crossing-property-by-domina/bxp-triangular-of-square.md) alone does not give the multi-arm estimates.

## Sources

- C. Garban and J. E. Steif, [*Noise Sensitivity of Boolean Functions and Percolation*](https://doi.org/10.1017/CBO9781139924160), Cambridge University Press (2015), [authors' text](https://www.math.chalmers.se/~steif/book.pdf), Chapter VI §§1.1–1.4, (VI.2)–(VI.3), and §§2.1–2.2, (VI.4)–(VI.8) and Proposition VI.6.
