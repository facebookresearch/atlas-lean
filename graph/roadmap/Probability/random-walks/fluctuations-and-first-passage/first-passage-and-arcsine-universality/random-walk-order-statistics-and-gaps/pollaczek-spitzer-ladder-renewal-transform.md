# Pollaczek–Spitzer transform of the ascending ladder renewal function

For a symmetric random walk with a continuous jump density, the renewal function of the strict ascending ladder heights has a Laplace–Stieltjes transform given by the Pollaczek–Spitzer factor at generating parameter one.

Let $S_0=0$ and $S_n=\sum_{j=1}^n X_j$, with i.i.d. real increments of continuous symmetric density $f$. Write $\widehat f(k)=\mathbb E[e^{ikX_1}]$. Let $H_j$ be the $j$-th [strict ascending ladder height](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md), with $H_0=0$. The renewal function is

$$
U(y)=\sum_{j=0}^\infty\mathbb P(H_j\le y),\qquad y\ge0.
$$

An infinite ladder epoch contributes no mass at finite $y$. Extend $U$ by zero at negative arguments. Its Lebesgue–Stieltjes measure $dU$ includes the jump from $U(0^-)=0$ to $U(0)=1$ as a unit atom at zero. For every $\lambda>0$,

$$
\int_{[0,\infty)} e^{-\lambda y}\,dU(y)
=\exp\!\left(-\frac{\lambda}{\pi}\int_0^\infty
\frac{\log(1-\widehat f(k))}{\lambda^2+k^2}\,dk\right).
$$

The ordinary Laplace transform of $U$ as a function is this same factor divided by $\lambda$. These transforms and the integral of the logarithm use the ordinary Lebesgue integral.

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](../fluctuation-theory-and-sparre-andersen/ladder-epochs-and-ladder-heights.md)
- [Characteristic function of a finite measure](../../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The one-sided Laplace transform](../../../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Independence of σ-fields, random variables and events](../../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on


- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)
- [Strict ladder renewal measure equals positive-meander occupation](ladder-renewal-meander-identity.md)
- [Pollaczek–Spitzer transform of positive-meander occupation at one](meander-transform-at-one.md)
- [Ordinary Laplace transform of cumulative meander occupation](meander-cumulative-laplace-transform.md)

## Sources

- C. Godrèche and J.-M. Luck, *New insights into the distribution of the topmost gap in random walks and Lévy flights*, J. Stat. Mech. (2025), 073207, [arXiv:2502.18391v2](https://arxiv.org/abs/2502.18391v2), §2, Eqs. (7)–(12), pp. 4–5 of the authors' version. Their $G$ counts records including the origin and $g$ is its measure derivative.
- S. N. Majumdar, P. Mounaix, and G. Schehr, *On the gap and time interval between the first two maxima of long random walks*, J. Stat. Mech. (2014), no. 9, [arXiv:1405.1222v2](https://arxiv.org/abs/1405.1222v2), §II, Eqs. (19), (22), and Appendix A. Their $h(\cdot,1)$ is the cumulative function.
