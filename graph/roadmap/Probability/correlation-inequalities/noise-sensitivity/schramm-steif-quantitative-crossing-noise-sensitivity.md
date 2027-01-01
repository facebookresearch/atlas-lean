# Schramm–Steif quantitative noise sensitivity for critical crossings

Let $A_m$ be the event of an open left-to-right crossing of an $(m+1)\times m$ box in critical bond percolation on $\mathbb Z^2$. Let $A'_m$ be the corresponding crossing of a grid approximation to a square of side $m$ in critical site percolation on the triangular lattice, as in Schramm–Steif §4.1. For either event write $N(A,\varepsilon)=\operatorname{Var}(\mathbb P(Y\in A\mid X))$, where $X$ is a uniform configuration and $Y$ is formed by flipping each bit independently with probability $\varepsilon$.

1. For the square bond events, there exists $\gamma>0$ with $N(A_m,m^{-\gamma})\to0$ as $m\to\infty$.
2. For the triangular site events, $N(A'_m,m^{-\gamma})\to0$ for every $0<\gamma<1/8$.

The claims are about a noise probability tending to zero. They give sufficient scales and do not identify the sharp threshold.

## Depends on

- [Conditional variance under independent bit flips](bit-flip-conditional-variance-from-revealment.md)
- [Critical triangular site percolation law](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-and-exploration/critical-law.md)
- [Site crossing between boundary arcs](../../percolation/conformal-invariance-of-percolation/critical-site-percolation-and-exploration/crossing.md)
- [Critical bond percolation measure on the square lattice](../../percolation/crossings/russo-seymour-welsh-theory/russo-seymour-welsh-bounds-for-critical-bond-per/critical-bond-measure.md)
- [Left–right crossing event of a general rectangle](../../percolation/crossings/russo-seymour-welsh-theory/rectangles-crossings-annuli-and-the-box-crossing/horizontal-crossing-event.md)

## Proof depends on

- [Conditional variance under independent bit flips](bit-flip-conditional-variance-from-revealment.md)
- [Low-revealment algorithms for critical percolation crossings](critical-percolation-crossing-algorithm-revealment.md)

## Proof sketch

In either case use that the crossing indicator has $\|\mathbf1_A\|_2^2=\mathbb P(A)\le1$. Since $\gamma>0$, for all sufficiently large $m$ the noise $m^{-\gamma}$ lies in $(0,1/2]$. The estimate from the level bounds gives $N(A,m^{-\gamma})\le\delta_m m^{2\gamma}/4$.

For triangular sites, choose $\eta>0$ with $2\gamma+\eta<1/4$ and use the revealment bound with exponent $-1/4+\eta$. For square bonds, choose $0<\gamma<a/2$ for the positive exponent $a$ from the square-lattice revealment bound. The same summation applies, as stated in the source for the square case, but it does not import the triangular $1/8$ range.

## Related results

- [Fixed-noise sensitivity of critical planar percolation crossings](fixed-noise-sensitivity-of-planar-crossings.md)
- [Sharp noise sensitivity threshold for percolation crossings](sharp-noise-sensitivity-threshold-for-percolation-crossings.md)

## Sources

- O. Schramm and J. E. Steif, [*Quantitative noise sensitivity and exceptional times for percolation*](https://doi.org/10.4007/annals.2010.171.619), Ann. of Math. (2) 171 (2010), 619–672, Theorems 1.6 and 1.7 and §4.1; [arXiv:math/0504586](https://arxiv.org/abs/math/0504586).
- C. Garban and J. E. Steif, [*Noise Sensitivity of Boolean Functions and Percolation*](https://doi.org/10.1017/CBO9781139924160), Institute of Mathematical Statistics Textbooks 5, Cambridge University Press (2015), Chapter VIII.
