# Brownian excursion space and excursion point process

The Brownian excursion point process $(e_s)_{s > 0}$ is defined as the local-time-indexed family of path segments away from $0$ over the jump intervals $(\tau_{s-}, \tau_s)$ of inverse local time.

Define the **excursion space** $U$ as the set of continuous functions $e : [0, \infty) \to \mathbb{R}$ for which there exists a finite strictly positive **lifetime** $\zeta(e) \in (0, \infty)$ such that $e(0) = 0$, $e(t) \ne 0$ for all $t \in (0, \zeta(e))$, and $e(t) = 0$ for all $t \ge \zeta(e)$, equipped with the uniform-convergence Borel $\sigma$-algebra $\mathcal{U}$. Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion with $B_0 = 0$ and inverse local time $\tau_s = \inf\{t \ge 0 : L_t^0 > s\}$. For every local-time index $s > 0$ such that $\tau_s - \tau_{s-} > 0$, define the **excursion** $e_s \in U$ of lifetime $\zeta(e_s) = \tau_s - \tau_{s-}$ by

$$
e_s(u) := \begin{cases} B_{\tau_{s-} + u} & \text{if } 0 \le u < \tau_s - \tau_{s-}, \\ 0 & \text{if } u \ge \tau_s - \tau_{s-}. \end{cases}
$$

Set $e_s = \partial$ (a cemetery state) whenever $\tau_s = \tau_{s-}$. The collection $\mathcal{N} = \sum_{s > 0 : \tau_s > \tau_{s-}} \delta_{(s, e_s)}$ is the **Brownian excursion point process** on $(0, \infty) \times U$.

## Depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](inverse-local-time-as-half-stable-subordinator.md)

## Proof depends on

- [Existence of Brownian motion](../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Inverse Brownian local time as a $1/2$-stable subordinator](inverse-local-time-as-half-stable-subordinator.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter XII, Section 2 (Brownian excursion space and point process, pp. 480–482).
- K. Itô, *Poisson point processes attached to Markov processes*, Proc. Sixth Berkeley Symp. Math. Statist. Probab. Vol. 3 (1972), 225–239.
