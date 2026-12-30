# Descent phase of the Tsaknakis–Spirakis algorithm

Let $(R, C)$ be an $n \times n$ bimatrix game, with the expected payoffs $R(\cdot, \cdot)$ and $C(\cdot, \cdot)$, the best-response sets $B_r$ and $B_c$, the regrets $\mathrm{reg}_r$ and $\mathrm{reg}_c$ and the maximum regret $g$ of [regrets and maximum regret of a mixed profile](regrets-and-maximum-regret-of-a-bimatrix-profile.md), and let $\delta > 0$.

- **Regret equalization.** For a profile $(x_0, y_0)$: if $\mathrm{reg}_r(x_0, y_0) \ge \mathrm{reg}_c(x_0, y_0)$, the result is $(x, y_0)$ for an optimal solution $x$ of the linear program that minimizes $\mathrm{reg}_r(x, y_0)$ over $x \in \Delta_n$ subject to $\mathrm{reg}_r(x, y_0) \ge \mathrm{reg}_c(x, y_0)$; otherwise it is $(x_0, y)$ for an optimal solution $y$ of the linear program that minimizes $\mathrm{reg}_c(x_0, y)$ over $y \in \Delta_n$ subject to $\mathrm{reg}_c(x_0, y) \ge \mathrm{reg}_r(x_0, y)$.
- **Primal program.** At a profile $(x, y)$, it minimizes $\gamma$ over $\gamma \in \mathbb{R}$ and $(x', y') \in \Delta_n \times \Delta_n$ subject to

    $$\gamma \ge R(e_i, y') - R(x, y') - R(x', y) + R(x, y) \quad (i \in B_r(y)), \qquad \gamma \ge C(x', e_j) - C(x', y) - C(x, y') + C(x, y) \quad (j \in B_c(x)).$$

- **Descent phase.** Starting from a profile, it repeats the following steps:
    1. replace the current profile by its regret equalization, and call the result $(x, y)$;
    2. take an optimal solution $(\gamma, x', y')$ of the primal program at $(x, y)$;
    3. if $\gamma - g(x, y) \ge -\delta$, stop, and output $(x_s, y_s) = (x, y)$;
    4. otherwise, make $\bigl(1 - \tfrac{\delta}{\delta + 2}\bigr)(x, y) + \tfrac{\delta}{\delta + 2}(x', y')$ the current profile and return to step 1.

The optimal solutions taken in these steps need not be unique; an output of the descent phase for $\delta$ is a profile $(x_s, y_s)$ at which some run of it stops.

## Depends on

- [Regrets and maximum regret of a mixed profile in a bimatrix game](regrets-and-maximum-regret-of-a-bimatrix-profile.md)

## Proof depends on

None (definition).

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31 (not read; unverified); read in arXiv:2204.11525v2, <https://arxiv.org/abs/2204.11525v2>: §3, the regret-equalization procedure, p. 4, and the primal program and the descent phase, p. 5.
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, whose algorithm the source presents in §3 (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
