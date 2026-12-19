# Progressive measurability of observables of an adapted càdlàg process

Let $E$ be a metric space with its Borel σ-algebra, and let $X=(X_u)_{u\ge 0}$ be an $E$-valued process adapted to a filtration $(\mathcal F_u)$ on a probability space $(\Omega,\mathcal F,\mathbb P)$. Suppose each path of $X$ is càdlàg (right-continuous with left limits). For every bounded Borel function $g:E\to\mathbb R$ and every $T\ge 0$, the map

$$(u,\omega)\longmapsto g\bigl(X_u(\omega)\bigr),\qquad (u,\omega)\in[0,T]\times\Omega,$$

is measurable for $\mathcal B([0,T])\otimes\mathcal F_T$. Thus $g(X)$ is progressively measurable. In particular, taking the union of the finite horizons $[0,n]$ gives joint measurability on $[0,\infty)\times\Omega$ for $\mathcal B([0,\infty))\otimes\mathcal F$. Only right continuity of the paths is needed.

To see this, round $u$ up to the next dyadic grid point, capped at $T$: put $q_n(u)=\min\{T,2^{-n}\lceil 2^n u\rceil\}$ for $n\ge 1$. On each Borel set where $q_n$ has a given value $r$, the approximation is $X_r$, which is $\mathcal F_T$-measurable by adaptedness. Since $q_n(u)\downarrow u$, these jointly measurable approximations converge to $X_u$ by right continuity. Compose the measurable limit with $g$; no continuity of $g$ is required.

## Depends on

- [Filtrations, adaptation and progressive measurability](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Measurable functions](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), Chapter 2, §1, p. 50, and Problems 1 and 2(a) of Chapter 2 (progressive measurability and Borel composition), <https://doi.org/10.1002/9780470316658>.
