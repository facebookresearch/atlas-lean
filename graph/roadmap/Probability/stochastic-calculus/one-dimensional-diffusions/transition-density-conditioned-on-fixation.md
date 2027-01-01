# Transition density of a diffusion conditioned on fixation

Let $X$ be a time-homogeneous Markov diffusion on $[0,1]$ with continuous paths and laws $P_x$ starting at $x$. Write $T_i = \inf\{t \ge 0 : X_t = i\}$ for $i \in \{0,1\}$, with $\inf\varnothing = \infty$, and $\tau = T_0 \wedge T_1$. Stop $X$ at $\tau$, so both endpoints are absorbing. From each $x \in (0,1)$ assume that $\tau$ is almost surely finite and that each endpoint has positive probability of being the first one hit.

For $t > 0$ and $0 < x < 1$, suppose the law $P_x(X_t \in dy,\ t < \tau)$ has Lebesgue density $p_t(x,y)$ on $(0,1)$. Let $F = \{T_1 < T_0\}$, $u(x) = P_x(F)$ and, for $0 < x \le 1$, let $Q_x$ be the law conditioned on fixation:

$$Q_x(B) = \frac{P_x(B \cap F)}{u(x)} \qquad \text{for every measurable event } B.$$

Under the laws $Q_x$, the stopped process is Markov with $1$ absorbing. Its transition density before absorption is the Doob $h$-transform with $h = u$: for $t > 0$ and $0 < x < 1$,

$$Q_x(X_t \in dy,\ t < \tau) = p_t(x,y)\,\frac{u(y)}{u(x)}\,dy, \qquad 0 < y < 1.$$

## Depends on

- [Markov family for a kernel family](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/is-kernel-markov-family.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Normalizing a measure on an event](../../foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)

## Proof depends on

- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)
- [The process after a deterministic time is a Markov family](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/is-kernel-markov-family-shift.md)
- [Path law of a Markov family](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/strong-markov-wright-fisher-with-selection/map-restrict-path-eq-comp.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), §7.1, p. 250, and §7.9, p. 287, the transition probability for conditioning on $T_1 < T_0$ in the [author's final version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf).
