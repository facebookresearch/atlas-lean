# Fresh marked Poisson input after a stopping time

Let classes $j=1,\ldots,r$ have independent [Poisson](../../../point-processes/poisson-processes/is-poisson-process.md) arrival processes $N_j$ of rates $\lambda_j>0$ with right-continuous paths, and let the $k$-th class-$j$ arrival bring the service requirement $B_{j,k}\ge 0$, where the $B_{j,k}$, $k\ge 1$, are i.i.d. with law $B_j$, and all these requirements are independent of one another and of the arrival processes. Write $V_j(t)=\sum_{k\le N_j(t)}B_{j,k}$ for the class-$j$ work arrived by time $t$, and

$$
Z(t)=\bigl(N_1(t),\ldots,N_r(t),V_1(t),\ldots,V_r(t)\bigr),\qquad t\ge 0,
$$

for the joint input, whose paths are right-continuous with left limits. Let $\mathcal F_t=\sigma(Z(s):s\le t)$ be its [natural filtration](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md), $\mathcal F_\infty=\sigma(Z(s):s\ge 0)$, and, for a [stopping time](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $T$ of $(\mathcal F_t)$, $\mathcal F_{T+}=\{F\in\mathcal F_\infty: F\cap\{T<t\}\in\mathcal F_t \text{ for all } t>0\}$. For every almost surely finite $(\mathcal F_t)$-stopping time $T$, the shifted input $(Z(T+u)-Z(T))_{u\ge 0}$ is [independent](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $\mathcal F_{T+}$ and has the same finite-dimensional distributions as $Z$. This is the strong Markov property of the input.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Natural filtration of a process](../../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/blumenthal-zero-one-law/natural-filtration.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Expansion

The statement is the strong Markov property of a Lévy process, applied to $Z$. Each class's input $(N_j,V_j)$ is the compound Poisson process with intensity $\lambda_j$ and jumps $(1,B_{j,k})$, hence a [Lévy process](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/levy-process-definition.md) in $\mathbb R^2$ (Schilling, Theorem 3.4), and the independent class inputs together form a Lévy process in $\mathbb R^{2r}$. A shorter route skips that step: $Z$ is itself one compound Poisson process in $\mathbb R^{2r}$ with intensity $\sum_j\lambda_j$, whose jump adds, with probability $\lambda_j/\sum_l\lambda_l$, one to $N_j$ and an independent copy of $B_j$ to $V_j$. A Lévy process started afresh at an almost surely finite stopping time is independent of the past and has its original law (Schilling, Theorem 4.12). A good expansion links pages for these steps, and links rather than restates the existing [Lévy process and characteristic exponent](../../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/levy-process-definition.md) and, for the fixed-time case, [A future Poisson increment is independent of the natural past](../../../point-processes/poisson-processes/poisson-martingales/poisson-future-increment-independent-of-past.md).

## Sources

- R. L. Schilling, *An Introduction to Lévy and Feller Processes*, 2016 course notes: Example 3.2.d), p. 17, and Theorem 3.4, p. 18 (a compound Poisson process in $\mathbb R^d$ is a Lévy process), and Theorem 4.12, p. 29 (strong Markov property for Lévy processes) (not read; unverified).
