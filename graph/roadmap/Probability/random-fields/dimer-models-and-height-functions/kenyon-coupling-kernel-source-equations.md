# Cauchy–Riemann equations in the source variable of Kenyon’s kernels

Let $U\subset\mathbb C$ be a bounded smooth Jordan domain with a marked point $b\in\partial U$. Write $F_0^U,F_1^U$ for its [normalized coupling kernels](kenyon-discrete-harmonic-coupling-function-asymptotics.md). Fix the target $w\in U$ and write the source as $z=x+iy$ with $x,y\in\mathbb R$.

At every $z\in U\setminus\{w\}$ the partial derivatives in $x$ and $y$ exist and satisfy

$$
\begin{aligned}
\partial_x F_0^U(z,w)+i\,\partial_y F_1^U(z,w)&=0,\\
\partial_x F_1^U(z,w)+i\,\partial_y F_0^U(z,w)&=0.
\end{aligned}
$$

## Depends on

- [Normalized coupling kernels on a marked domain](kenyon-discrete-harmonic-coupling-function-asymptotics.md)
- [Jordan curves in the plane](../../../Dynamics/complex-dynamics/parameter-space-of-cubic-polynomials/is-jordan-curve.md)
- [Coordinate partial derivatives of a complex-valued function](../../../Analysis/complex-analysis/cauchy-theory/cauchy-riemann-equations/cauchy-riemann-equations-at-a-point.md)

## Proof depends on

- [Discrete coupling function and its parity classes](kenyon-discrete-coupling-boundary-data.md)
- [Off-diagonal coupling asymptotics and parity projections](kenyon-discrete-harmonic-coupling-function-asymptotics.md)

## Expansion

Isolate the four-term lattice equation in the source variable (Kenyon, §5.3, proof of Proposition 15, p. 17 of the author version below). Find a source for the estimates justifying the limit of its difference quotients, including the source regularity needed for the Cauchy–Riemann criterion. Distinguish the fixed flat neighborhood of the mark from the shrinking neighborhoods in the last paragraph of the proof of Theorem 13 (p. 16 of the same version).

## Sources

- R. Kenyon, *Conformal invariance of domino tiling*, Ann. Probab. 28 (2000), 759–795. Numbering and pages follow the [author version, arXiv:math-ph/9910002v1](https://arxiv.org/pdf/math-ph/9910002v1): §5.3, p. 14 (kernels), Theorem 13 and the parity convention on p. 15, and the last two displays on p. 17 in the proof of Proposition 15.
