# Fresh marked Poisson input after a stopping time

Let classes $j=1,\ldots,K$ have independent [Poisson](../../../point-processes/poisson-processes/is-poisson-process.md) arrival processes $N_j$ of rates $\lambda_j>0$, and let the $k$-th class-$j$ arrival bring the service requirement $B_{j,k}\ge 0$, where the $B_{j,k}$, $k\ge 1$, are i.i.d. with law $B_j$, and all these requirements are independent of one another and of the arrival processes. Write $W_j(t)=\sum_{k\le N_j(t)}B_{j,k}$ for the class-$j$ work arrived by time $t$, and

$$
Z(t)=\bigl(N_1(t),\ldots,N_K(t),W_1(t),\ldots,W_K(t)\bigr),\qquad t\ge 0,
$$

for the joint input, with natural filtration $\mathcal F_t=\sigma(Z(s):s\le t)$ and $\mathcal F_{T+}=\{F\in\mathcal F_\infty: F\cap\{T<t\}\in\mathcal F_t \text{ for all } t>0\}$. For every almost surely finite $(\mathcal F_t)$-stopping time $T$, the shifted input $(Z(T+u)-Z(T))_{u\ge 0}$ is independent of $\mathcal F_{T+}$ and has the same finite-dimensional distributions as $Z$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Expansion

Link pages for the three steps. Each class's input $(N_j,W_j)$ is the compound Poisson process with intensity $\lambda_j$ and jumps $(1,B_{j,k})$, hence a Lévy process in $\mathbb R^2$ (Schilling, Theorem 3.4). The independent class inputs together form a Lévy process in $\mathbb R^{2K}$. A Lévy process started afresh at an almost surely finite stopping time is independent of the past and has its original law (Schilling, Theorem 4.12).

## Sources

- R. L. Schilling, [*An Introduction to Lévy and Feller Processes*](https://arxiv.org/pdf/1603.00251v2), 2016 course notes, Example 3.2.d) and Theorem 3.4 (a compound Poisson process in $\mathbb R^d$ is a Lévy process) and Theorem 4.12 (strong Markov property for Lévy processes), pp. 16–17 and 29.
