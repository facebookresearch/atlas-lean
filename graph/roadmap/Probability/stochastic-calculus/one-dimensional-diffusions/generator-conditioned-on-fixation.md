# Generator of a diffusion conditioned on fixation

Let $X$ be a continuous time-homogeneous Markov diffusion on $[0,1]$, stopped at the first hit of $0$ or $1$. Under the law $P_x$ starting at any $x \in (0,1)$, assume that this time is almost surely finite, that either endpoint can be hit first with positive probability and that the transition law at each $t > 0$ has a Lebesgue density on the interior. As in the [conditioned transition law](transition-density-conditioned-on-fixation.md), let $u(x)$ be the probability of hitting $1$ first, $Q_x$ the law given that event and $E_x^Q$ its expectation.

Under each $P_x$, suppose that $X$ solves the martingale problem in its natural filtration for

$$Lf = \tfrac12\sigma^2 f'' + \mu f'$$

on twice continuously differentiable functions $f$ with compact support in $(0,1)$, with $f$ and $Lf$ extended by zero at the endpoints. The drift $\mu$ and infinitesimal variance $\sigma^2$ are continuous on $(0,1)$, with $\sigma^2 > 0$ there. Let $S$ be an increasing scale function, continuous and finite on $[0,1]$, with $S \in C^2(0,1)$, $S' > 0$ and $LS = 0$ on $(0,1)$.

The diffusion conditioned on fixation has infinitesimal variance $\sigma^2$ and drift

$$\mu_{\mathrm{fix}}(x) = \mu(x) + \sigma^2(x)\frac{S'(x)}{S(x)-S(0)}, \qquad 0 < x < 1.$$

More precisely, for every such test function $f$ and $0 < x < 1$ its generator satisfies

$$\lim_{t\downarrow 0}\frac{E_x^Q[f(X_t)]-f(x)}{t} = \frac{L(uf)(x)}{u(x)} = \tfrac12\sigma^2(x) f''(x) + \mu_{\mathrm{fix}}(x) f'(x).$$

## Depends on

- [Transition density of a diffusion conditioned on fixation](transition-density-conditioned-on-fixation.md)
- [Martingale problems](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Backward generator of a one-dimensional diffusion](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/diffusion-generator.md)

## Proof depends on

- [Scale function and exit probabilities for one-dimensional diffusions (process level)](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), §7.1, p. 250 (generator), §7.4, Theorem 7.7 and (7.19), pp. 263–264 (exit probability in scale coordinates), and §7.9, p. 288, the generator calculation through (7.52), in the [author's final version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf).
