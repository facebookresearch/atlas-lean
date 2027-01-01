# Williams's path decomposition at the minimum of a regular diffusion

A regular diffusion that drifts to its upper boundary splits at its overall minimum into two conditionally independent diffusions, each a Doob transform of the original by a shifted scale function; the law of the minimum is explicit in the scale function.

Let $(X_t)_{0 \le t < \zeta}$ be a regular diffusion on an interval $(A, B)$ with infinitesimal generator $\mathcal G$ and scale function $s$, such that $X_0 = b \in (A, B)$, $s(A) = -\infty$, $s(B) < \infty$, and $\zeta = \inf\{t : X_{t-} = B\}$ almost surely. Let $\gamma = \inf\{X_t : 0 \le t < \zeta\}$. Then:

1. Almost surely there is a unique $\rho$ with $X_\rho = \gamma$, and for $x \le b$,

    $$
    \mathbb P(\gamma < x) = \frac{s(B) - s(b)}{s(B) - s(x)}.
    $$

2. Conditionally on $\gamma$, the processes $(X_t)_{0 \le t \le \rho}$ and $(X_{t + \rho})_{0 \le t < \zeta - \rho}$ are independent. The first is a diffusion in $(A, B)$ with generator $[s(B) - s]^{-1}\, \mathcal G\, [s(B) - s]$ started at $b$ and stopped at $\gamma$; the second is a diffusion in $[\gamma, B)$ with generator $[s - s(\gamma)]^{-1}\, \mathcal G\, [s - s(\gamma)]$ started at $\gamma$ and killed at $B$.
3. With $\sigma = \sup\{t : X_t = b\}$, the process $(X_{t + \sigma})_{0 \le t < \zeta - \sigma}$ is a diffusion in $[b, B)$ with generator $[s - s(b)]^{-1}\, \mathcal G\, [s - s(b)]$ started at $b$ and killed at $B$.

## Depends on

- [Regular diffusions on an interval and their scale functions](../regular-diffusions/regular-diffusion-on-an-interval.md)
- [Backward generator of a one-dimensional diffusion](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)
- [Scale function of a one-dimensional diffusion](../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function.md)

## Proof depends on

- [Hitting probabilities and overall minimum of a regular diffusion that drifts upwards](../regular-diffusions/hitting-probabilities-and-overall-minimum.md), for the law of $\gamma$
- [Conditioning a regular diffusion on hitting or avoiding a lower level](../regular-diffusions/conditioning-on-hitting-or-avoiding-a-lower-level.md), for the two transformed generators
- [The path of a regular diffusion after its last visit to a level](../regular-diffusions/path-after-the-last-visit-to-a-level.md), for item 3 and for the diffusion started at $\gamma$ in item 2
- [The paths of a regular diffusion before and after its overall minimum](../regular-diffusions/paths-before-and-after-the-overall-minimum.md), for the uniqueness of $\rho$ and for item 2
- [Existence of regular conditional distributions (kernel form)](../../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md), for the conditional law of the path after the minimum, on the standard Borel space of paths
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md), for the lifetime as the first hitting time of the added point on the space of continuous paths
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md), for a countable family of path events that determines a law

## Related results

- [Williams's decomposition of Brownian motion killed at zero](williams-decomposition-of-brownian-motion-killed-at-zero.md), the case of a Brownian motion, with the [three-dimensional Bessel process](three-dimensional-bessel-process.md)

## Sources

- L. C. G. Rogers, *Williams' characterisation of the Brownian excursion law: proof and applications*, Séminaire de Probabilités XV, Lecture Notes in Mathematics 850, Springer (1981), 227–250, [Numdam](http://www.numdam.org/item/SPS_1981__15__227_0/), Section 3, Theorem 3.4 and equations (18)–(22) (pp. 237–238), there stated as a slight extension of Theorem 2.4 of the second source, and the remark on p. 240.
- D. Williams, *Path decomposition and continuity of local time for one-dimensional diffusions I*, Proc. London Math. Soc. (3) 28 (1974), 738–768, Theorem 2.4 (not read; unverified).
- J. Pitman and M. Yor, *Decomposition at the maximum for excursions and bridges of one-dimensional diffusions*, in *Itô's Stochastic Calculus and Probability Theory* (N. Ikeda, S. Watanabe, M. Fukushima and H. Kunita, eds.), Springer (1996), 293–310, Section 2.1 (the decomposition at the maximum over a finite time interval, Theorem 2, and the attribution of the decomposition at the ultimate maximum to the second source), authors' copy: [PDF](https://www.stat.berkeley.edu/~pitman/agreement.pdf).
