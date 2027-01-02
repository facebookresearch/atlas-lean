# Aldous oscillation control without compact containment

Let $(E,r)$ be a separable metric space with its Borel $\sigma$-algebra and let $T>0$. For each $n$ let $X^n$ have càdlàg paths in $D([0,T],E)$ and be adapted to a filtration $(\mathcal F^n_t)_{0\leq t\leq T}$ on its own probability space with probability measure $\mathbb P_n$. Neither completeness nor right continuity of the filtration is required.

Suppose that for every sequence of stopping times $\rho_n$ taking values in $[0,T]$ and every sequence of deterministic delays $u_n\geq 0$ tending to zero,

$$
r\bigl(X^n_{\rho_n},X^n_{(\rho_n+u_n)\wedge T}\bigr)\longrightarrow 0
\quad\text{in probability}.
$$

The shifted time is capped at $T$, so the condition also tests increments ending at $T$.

For $x\in D([0,T],E)$ and $0 < \delta < T$ define

$$
w'(x,\delta)=\inf_{(t_i)}\ \max_{1\leq i\leq m}
\sup_{s,t\in[t_{i-1},t_i)}r\bigl(x(s),x(t)\bigr).
$$

The infimum ranges over all finite partitions $0=t_0 < t_1 < \cdots < t_m=T$ with $t_i-t_{i-1}>\delta$ for every $i$. Even the last interval excludes its right endpoint.

For every $\eta>0$ the event $\{w'(X^n,\delta)\geq\eta\}$ is measurable, and

$$
\lim_{\delta\downarrow0}\limsup_{n\to\infty}
\mathbb P_n\!\left(w'(X^n,\delta)\geq\eta\right)=0.
$$

No compact containment or bound on the largest jump is assumed.

## Depends on

- [Skorokhod space for a metric state space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Short optional intervals from deterministic Aldous shifts](short-optional-intervals-from-deterministic-aldous-shifts.md)
- [Hitting times after an index are stopping times](../../martingales/stopping-times-and-martingale-problems/hitting-times-after-an-index-are-stopping-times.md): on each finite grid.
- [Markov's inequality](../../stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Polish spaces](../../../Topology/descriptive-set-theory/polish-spaces/polish-spaces.md)
- [Borel and coordinate sigma-algebras on the Skorokhod space](borel-sigma-algebra-of-d-equals-the-coordinate-s.md): for paths in the metric completion of $E$.
- [The J1 distance for metric-valued paths](j1-distance-for-metric-valued-paths.md)

## Expansion

Check that the strict sublevel sets of the modulus are open for the J1 topology. Bound the number of successive exits and handle a short last interval without assuming the last exit is an optional time.

## Sources

The modulus estimate and measurability assertion are derived here.
