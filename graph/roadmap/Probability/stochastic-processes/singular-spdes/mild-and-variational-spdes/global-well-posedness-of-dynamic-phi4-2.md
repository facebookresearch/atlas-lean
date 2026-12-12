# Global well-posedness for periodic Φ⁴₂ from distributional data

Let $\mathbb T^2$ be the unit torus. Use $\mathcal C^s$ for the closure of smooth functions in the inhomogeneous $B^s_{\infty,\infty}$ norm. Fix $0<\alpha_0<1/3$ and $\beta,\gamma>0$ such that $(\beta+\alpha_0)/2<\gamma<1/3$. For each $x\in\mathcal C^{-\alpha_0}$ and real polynomial coefficients $a_0,a_1,a_2,a_3$ with $a_3>0$, use the [periodic shifted mild equation](periodic-phi4-shifted-local-lifespan.md), driven by the [unit-noise shifted Wick fields](periodic-shifted-wick-powers.md) with start time zero.

With the probability law of the shifted enhancement, for each fixed deterministic $x$ there almost surely exists a unique global mild remainder $v\in C((0,\infty),\mathcal C^\beta)$ with initial datum $x$. Thus $X(t;x)=Z_0(t)+v(t)$ gives the global solution with this renormalization convention. In the pure cubic case the drift is $-:X^3:$ and the linear generator is $\Delta-1$. The initial condition is not sampled from a Gibbs law.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Short-time control for the shifted periodic Φ⁴₂ remainder](periodic-phi4-shifted-local-lifespan.md) (precise mild-solution class)
- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md) (noise, coefficients, and spaces)

## Proof depends on

- [Shifted Wick powers for the periodic stochastic quantization equation](periodic-shifted-wick-powers.md) (almost-sure finiteness of the enhancement norms)
- [Short-time control for the shifted periodic Φ⁴₂ remainder](periodic-phi4-shifted-local-lifespan.md)
- [Initial-data-independent energy bound for periodic Φ⁴₂](periodic-phi4-uniform-energy-bound.md)

## Expansion

State the finite-volume embedding $L^p(\mathbb T^2)\hookrightarrow\mathcal C^{-\alpha_0}$ in the smooth-completion convention, using Proposition A.3 and (A.6) with an even $p>2/\alpha_0$. State the bound on the translated coefficient paths on a compact interval away from zero and the continuation with initial condition given by the remainder at the new left endpoint, as in the proof of Theorem 3.9. This continuation uses the same translated coefficient paths; it does not require the fresh-noise Markov restart.

## Sources

- P. Tsatsoulis and H. Weber, *Spectral gap for the stochastic quantization equation on the 2-dimensional torus*, Ann. Inst. H. Poincaré Probab. Statist. 54 (2018), 1204–1249, [journal version](https://doi.org/10.1214/17-AIHP837), (1.6), p. 1207, Remark 3.1 and Definition 3.2, p. 1211, Theorem 3.9 and its proof, p. 1219, and Propositions A.2–A.3, pp. 1241–1242.
- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, [journal version](https://doi.org/10.1214/16-AOP1116), Remark 1, p. 2402, and §6, Theorems 6.1–6.3, pp. 2445–2455, for the earlier periodic global argument with a different assignment of the initial datum to the heat part.
