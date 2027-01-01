# Short optional intervals from deterministic Aldous shifts

Let $(E,r)$ be a separable metric space with its Borel $\sigma$-algebra and let $T>0$. For each $n$ let $X^n$ have càdlàg paths in $D([0,T],E)$ and be adapted to a filtration $(\mathcal F^n_t)_{0\leq t\leq T}$ on its own probability space with probability measure $\mathbb P_n$. The filtration need not be complete or right-continuous. All random times below take values in $[0,T]$.

A stopping time $\rho$ satisfies $\{\rho\leq t\}\in\mathcal F^n_t$ for every $t$. Call $\sigma$ an **optional time** if $\{\sigma < t\}\in\mathcal F^n_t$ for every $t$. For $h,\varepsilon>0$ put

$$
a_n(h,\varepsilon)=\sup_{\rho,\,0\leq u\leq h}
\mathbb P_n\!\left(r\bigl(X^n_\rho,X^n_{(\rho+u)\wedge T}\bigr)>\varepsilon\right),
$$

where $\rho$ ranges over stopping times and $u$ is deterministic. The symbol $\wedge$ denotes minimum.

Suppose that for every sequence of stopping times $\rho_n$ and every sequence of constants $u_n\geq 0$ tending to zero,

$$
r\bigl(X^n_{\rho_n},X^n_{(\rho_n+u_n)\wedge T}\bigr)\longrightarrow 0
\quad\text{in probability}.
$$

Then for every $\varepsilon>0$,

$$
\lim_{h\downarrow0}\limsup_{n\to\infty}a_n(h,\varepsilon)=0.
$$

For each $n$, allowing optional times in the supremum leaves it unchanged. For any two optional times $\sigma\leq\tau$ and every $h,\varepsilon>0$,

$$
\mathbb P_n\!\left(\tau-\sigma\leq h,\ r(X^n_\sigma,X^n_\tau)>2\varepsilon\right)
\leq 4a_n(2h,\varepsilon).
$$

The gap restriction is part of the event, not an assumption on every outcome. The estimate includes $\tau=T$.

## Depends on

- [Skorokhod space for a metric state space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Compare optional times with their positive delays capped at $T$. Account for the overlap of the two forward intervals even when one starts at $T$.

## Sources

The uniform and optional-time estimates are derived here.

- D. Aldous, *Stopping times and tightness*, Annals of Probability 6 (1978), 335–340 (not read; unverified), for the condition on stopping times.
