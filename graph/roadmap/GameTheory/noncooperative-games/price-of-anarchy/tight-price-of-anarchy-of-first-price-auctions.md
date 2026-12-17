# Jin–Lu: the price of anarchy of the first-price auction is 1 − 1/e²

In a single-item first-price auction with independent private values, every Bayes–Nash equilibrium, under every tie-breaking rule, has expected welfare at least 1 − 1/e² times the expected maximum value, and this constant is the best possible.

**Theorem (Jin and Lu, 2023).** A single item is sold to $n \ge 1$ bidders. Bidder $i$ has a value $v_i \ge 0$ drawn from a distribution $V_i$ on $[0, \infty)$, independently across bidders, and submits a nonnegative bid according to a possibly randomized strategy $s_i(v_i)$. A *first-price auction* $x$ allocates the item to a highest bidder, choosing among tied highest bidders by an arbitrary, possibly randomized, tie-breaking rule that is part of $x$, and the winner pays its bid; a strategy profile $s$ is a Bayes–Nash equilibrium for $(V, x)$ if, for every bidder $i$ and every value in the support of $V_i$, every bid in the support of $s_i(v_i)$ maximizes $i$'s interim utility $(v_i - b) \cdot \Pr[i \text{ wins with bid } b]$. Let $\mathrm{OPT}(V) = \mathbb E[\max_i v_i]$ and let $\mathrm{FPA}(V, x, s)$ be the expected value of the winner. Then for every $n$, every $V$ with $\mathrm{OPT}(V) < \infty$, every tie-breaking rule $x$ and every Bayes–Nash equilibrium $s$ of $(V, x)$,

$$
\mathrm{FPA}(V, x, s) \ge \Bigl(1 - \frac{1}{e^2}\Bigr) \mathrm{OPT}(V),
$$

and the constant is tight: the price of anarchy, the infimum of the welfare fraction $\mathrm{FPA}(V, x, s)/\mathrm{OPT}(V)$ over all such $(n, V, x, s)$ with $0 < \mathrm{OPT}(V) < \infty$, equals $1 - 1/e^2 \approx 0.8647$. For $n = 1$ the ratio is always $1$; the infimum is approached only as the number of bidders grows.

## Expansion

The tight instances have $n + 1$ bidders with $n = \lceil 3/\varepsilon \rceil \ge 4$: one high-value bidder $H$ (the monopolist), whose value lies in $[1 - 1/n, 1 - 4/(e^2 n)]$, and $n$ independent, identically distributed low-impact bidders $L$ with values in $[0, 1 - 2/e^2]$. The instance is specified through its equilibrium bid distributions on $[0, 1 - 4/e^2]$, defined by explicit formulas, and both $H$ and every $L$ bid $0$ with positive probability. The equilibrium uses the tie-breaking rule that gives the item to $H$ when all bids are $0$. Then $\mathrm{OPT} \ge 1 - \varepsilon$, because $H$ always has the highest value, while the equilibrium welfare is at most $1 - 1/e^2$; letting $\varepsilon \to 0$ shows the bound cannot be improved.

The lower bound does not use smoothness. It reformulates equilibria in terms of bid distributions: the bid-to-value mappings of an equilibrium are increasing and determine the value distributions, so the problem becomes an optimization over bid distributions. A sequence of reductions then transforms any instance into a canonical worst case consisting of one monopolist and one pseudo bidder representing the maximum bid of the others, without increasing the ratio, and the welfare of the canonical instance is minimized by a variational computation that yields $1 - 1/e^2$.

Key unstated prerequisites needed before this node is ready for formalization:

- Bayes–Nash equilibria of the first-price auction with independent values and arbitrary randomized tie-breaking, including equilibria with atoms in the bid distribution.
- The structural characterization of equilibrium bid distributions and bid-to-value mappings, and the existence of an equilibrium for some tie-breaking rule.
- The reductions to a monopolist and a pseudo bidder and the variational minimization over bid distributions that produce the constant $1 - 1/e^2$.

## Depends on

- [Price of anarchy](is-price-of-anarchy.md)
- [Bayesian Nash equilibrium](../extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md)

## Proof depends on

- [Price of anarchy](is-price-of-anarchy.md)
- [Bayesian Nash equilibrium](../extensive-form-repeated-and-bayesian-games/finite-bayesian-games-and-the-agent-normal-form/is-bayes-nash.md)

## Sources

- Yaonan Jin and Pinyan Lu, "First Price Auction is $1 - 1/e^2$ Efficient", *Journal of the ACM* 70(5), 2023, 1–86, [https://doi.org/10.1145/3617902](https://doi.org/10.1145/3617902) (main theorem, stated in the abstract).
- Yaonan Jin and Pinyan Lu, "First Price Auction is $1 - 1/e^2$ Efficient", arXiv version, [https://arxiv.org/abs/2207.01761v2](https://arxiv.org/abs/2207.01761v2) (Definition 1.2 and Theorem 1; Definitions 2.1–2.3 and Theorem 2; Section 6 with Example 4 and Lemmas 6.1 and 6.2 for the tight instances).
