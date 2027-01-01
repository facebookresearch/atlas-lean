# Multiscale lower bound for exact Brownian thick points

The normalized measures on the squares with perfect centers yield a nonzero finite-energy measure on the exact-limit thick-point set with positive probability. Brownian scaling and the germ zero–one law turn this into an almost-sure lower bound.

Let $B$ be standard planar Brownian motion from $0$, stopped at its first hit $\theta$ of the unit circle. For each fixed $0<a<2$, define

$$
F_a=\left\{x\in D(0,1):\lim_{r\downarrow0}\frac{\mu_\theta(D(x,r))}{r^2(\log(1/r))^2}=a\right\}.
$$

Then almost surely $\dim_{\mathrm H}F_a\ge2-a$.

More precisely, fix $0<s<2-a$. Use the squares of side $2\varepsilon_n$ and the indicators $Y_{n,i}$ with probabilities $q_{n,i}$ from the [one- and two-center estimates](perfect-brownian-centre-one-and-two-point-estimates.md). Form $\nu_n$ by giving square $i$ the Lebesgue density $Y_{n,i}/q_{n,i}$. Its expected mass is $|S|=\varepsilon_1^2$, and its mass second moment and expected $s$-energy are bounded uniformly in $n$. Here the energy of a measure $\nu$ is $\iint |x-y|^{-s}\,d\nu(x)\,d\nu(y)$. With positive probability a subsequence converges weakly to a nonzero measure of finite $s$-energy carried by $F_a$.

## Depends on

- [Thick points of planar Brownian occupation time](thick-points-of-planar-brownian-motion.md).
- [One- and two-center estimates for perfect Brownian excursion counts](perfect-brownian-centre-one-and-two-point-estimates.md), for the grid and density weights.
- [Hausdorff measure](../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md).

## Proof depends on

- [Occupation at centers with prescribed Brownian excursion counts](perfect-brownian-excursion-occupation-transfer.md).
- [The Paley–Zygmund inequality](../../concentration-inequalities/paley-zygmund.md).
- [Blumenthal zero-one law](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/zero-one-natural-germ.md).

## Expansion

State the finite Riesz energy criterion for Hausdorff dimension (the source's reference [13], Theorem 8.7). Use it after the mass and energy bounds in (3.10) and (3.14)–(3.19), using the occupation transfer to identify the limiting set. For the probability-one step, separate (3.2) from the germ argument: use Frostman's lemma and the polarity of singletons for planar Brownian motion to show that excluding an independent future path does not lower the dimension of the earlier analytic set. Use (3.1) and scaling to get the zero–one conclusion without assuming that the exact-limit level sets are monotone.

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, [*Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*](https://doi.org/10.1007/BF02401841), Acta Math. 186 (2001), 239–270, Section 3, equations (3.1)–(3.2), (3.5)–(3.10), (3.14)–(3.16), and the weak-limit argument thereafter.
