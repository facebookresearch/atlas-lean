# A pumpable simple cycle in a one-letter run

Consider a cycle $\pi$ in a run of a one-counter net reading a single repeated letter $\sigma$, with the counter nonnegative throughout. A cycle starts and ends in the same control state; its effect is the final counter minus the initial counter. If $\pi$ has positive effect (respectively, nonnegative effect), then a sequence of not necessarily contiguous positions of $\pi$ gives a simple $\sigma$-cycle of effect $e>0$ (respectively, $e\geq 0$). A simple cycle has no proper infix that is a cycle.

The simple cycle can be pumped from the first occurrence of its starting state in $\pi$: for every $m\in\mathbb N$, inserting $m$ traversals there gives a run with effect $\operatorname{eff}(\pi)+me$.

## Depends on

- [Counter nets](counter-nets.md)
- [Runs of a counter net](is-run.md)

## Proof depends on

No further prerequisites.

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §2, p. 232 (cycles and effects), and §4.2, Lemma 3, pp. 236–237.
