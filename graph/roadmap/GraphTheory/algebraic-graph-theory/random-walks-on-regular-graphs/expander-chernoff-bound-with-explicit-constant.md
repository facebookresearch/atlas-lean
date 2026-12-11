# Expander Chernoff bound with gap-dependent exponent and constant 36

Let $G$ be a regular multigraph on a finite nonempty set $V$ with nonempty label set and spectral expansion $\lambda$, and let $B \subseteq V$ have density $\beta$. For a walk with $t$ steps from a uniform start, visiting $v_0, \dots, v_t$, and every $\delta > 0$,

$$\Pr\Bigl[\Bigl|\frac{|\{i \le t : v_i \in B\}|}{t + 1} - \beta\Bigr| > \delta\Bigr] \le 2\exp\Bigl(-\frac{(1 - \lambda)\,\delta^2\,(t + 1)}{36}\Bigr).$$

Unlike the additive form $\lambda + \varepsilon$, this deviation bound is useful for every $\lambda < 1$.

## Expansion

Statement prerequisites:

- [Probability of an event for a random walk on a regular graph](../../graph-families-and-operations/expander-graphs/walk-prob.md)
- [Walk Lambda](../../graph-families-and-operations/expander-graph-operations/spectral-expansion.md)

Proof prerequisites:

- [Chernoff bound for expander walks](../../graph-families-and-operations/expander-graphs/chernoff-bound-expander-walk.md)

## Sources

- S. Arora, B. Barak, "Computational Complexity: A Modern Approach", web draft of 2007-01-08, 2007.
- S. P. Vadhan, "Pseudorandomness", Foundations and Trends in Theoretical Computer Science, 2012.
