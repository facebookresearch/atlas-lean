# Uniform positive-time moment bounds for periodic Φ⁴₂

Let $X(t;x)$ be the [global periodic stochastic quantization solution](global-well-posedness-of-dynamic-phi4-2.md) started from $x\in\mathcal C^{-\alpha_0}$ on the unit two-dimensional torus, where $0<\alpha_0<1/3$ and the drift polynomial has degree three with $a_3>0$. Use the stationary Wick reference and the smooth-completion convention for $\mathcal C^s$ specified on the [shifted Wick powers page](periodic-shifted-wick-powers.md).

For every $\alpha>0$ and $p\ge2$,

$$
\sup_{x\in\mathcal C^{-\alpha_0}}\ \sup_{t>0}\ (t^{p/2}\wedge 1)\,\mathbb E\,\|X(t;x)\|_{\mathcal C^{-\alpha}}^p<\infty .
$$

The supremum over data and time is outside the expectation. This is a bound on the full solution at positive times, distinct from the pathwise energy bound on the remainder.

## Depends on

- [Expectation of a random variable](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Global well-posedness for periodic Φ⁴₂ from distributional data](global-well-posedness-of-dynamic-phi4-2.md)
- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md)

## Proof depends on

- [Comparison of $L^p$ seminorms on a finite measure space](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/e-lp-norm-le-e-lp-norm-mul-rpow-measure-univ.md)
- [Initial-data-independent energy bound for periodic Φ⁴₂](periodic-phi4-uniform-energy-bound.md)
- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md) (weighted moments and time-homogeneous restart law)
- [Restart and Markov property for periodic Φ⁴₂](periodic-phi4-restart-and-markov.md) (restart at time $t-1$)

## Expansion

Record the $L^p$-to-negative-Besov embedding and how the even energy index is chosen for a given moment exponent. For small positive time retain the factor $t^{p/2}$; for $t>1$ restart at $t-1$ and bound only from the shifted noise on this interval, not with a fixed-horizon estimate whose constant grows with $t$.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), Corollary 3.10, (3.24)–(3.25), and Remark 3.11, pp. 1219–1220; Lemma 4.1, pp. 1220–1221.
