# Pumping a one-letter run in factorial steps

Let $V$ be a one-counter net with state set $Q$. Let $\rho$ be a run of $V$ on $\sigma^n$ for a letter $\sigma$ and $n\in\mathbb N$, with the counter nonnegative throughout. Suppose $\rho$ traverses a cycle of nonnegative effect. Then for every $m\in\mathbb N$ one can pump a nonnegative simple cycle in $\rho$ to obtain a run $\rho'$ on $\sigma^{n+m\,|Q|!}$, again with nonnegative counter throughout, such that $\operatorname{eff}(\rho')\geq\operatorname{eff}(\rho)$. Here effect means final minus initial counter value.

## Depends on

- [Counter nets](counter-nets.md)
- [Runs of a counter net](is-run.md)

## Proof depends on

- [A pumpable simple cycle in a one-letter run](pumpable-simple-cycle.md)

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §2, p. 232, and §4.2, Corollary 1, p. 237.
