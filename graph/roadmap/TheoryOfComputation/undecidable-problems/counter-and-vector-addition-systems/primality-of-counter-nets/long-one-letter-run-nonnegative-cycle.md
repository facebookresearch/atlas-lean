# Long one-letter runs contain a nonnegative cycle

Let $V$ be a one-counter net, let $\sigma$ be an input letter, and fix a configuration $(q,n)$ with $n\in\mathbb N$. There exists $N\in\mathbb N$ such that, for every $N'\geq N$, every run on $\sigma^{N'}$ from $(q,n)$ whose counter stays nonnegative traverses a cycle of nonnegative effect. That is, some nonempty segment returns to its starting control state with counter value at least as large as at the beginning of the segment.

## Depends on

- [Counter nets](counter-nets.md)
- [Runs of a counter net](is-run.md)

## Proof depends on

- [Counter bound without a positive cycle](counter-bound-without-positive-cycle.md)

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §2, p. 232, and §4.2, Lemma 2, p. 236.
