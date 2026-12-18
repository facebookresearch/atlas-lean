# Time spent in a state

For a matrix $Q$, states $i$ and $a$, a time $t \ge 0$ and a step
sequence $\omega$, let $X$ be the path of the chain started at $i$ driven by $\omega$
(`ctmcPath`). The time that $X$ spends in $a$ during $[0, t]$ is

$$R_a(t) = \int_0^t \mathbf 1[X_s = a]\, ds,$$

an integral over real $s \in [0, t]$.

## Sources

- introduced here, for the Markov reward $R_w(t)$ of V. N. Minin and M. A. Suchard, *Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §1, equation (1.4), with the reward vector $w$ of the state $a$ ($w_a = 1$ and $w_k = 0$ for $k \ne a$).
