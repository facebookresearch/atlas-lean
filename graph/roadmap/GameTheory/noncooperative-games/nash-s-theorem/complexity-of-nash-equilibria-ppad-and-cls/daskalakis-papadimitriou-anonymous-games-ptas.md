# Daskalakis–Papadimitriou: approximation scheme for anonymous games

In an anonymous game every player has the same constant number of strategies and its own payoff function of its strategy and the numbers of other players choosing each strategy; for every fixed accuracy an approximate well-supported Nash equilibrium is computable in time polynomial in the number of players.

**Theorem (Daskalakis and Papadimitriou, 2015).** An *anonymous game* $G = (n, \xi, \{u^i_\ell\})$ has players $[n] = \{1, \dots, n\}$ with $n \ge 2$, a common strategy set $[\xi]$ with $\xi \ge 2$, and for every player $i$ and strategy $\ell$ a payoff function $u^i_\ell : \Pi^{\xi}_{n-1} \to [0, 1]$ on the set $\Pi^{\xi}_{n-1}$ of tuples $(x_1, \dots, x_\xi)$ of nonnegative integers with sum $n - 1$; the value $u^i_\ell(x)$ is player $i$'s payoff for playing $\ell$ when $x_t$ of the other players play $t$. Players may have different payoff functions; anonymity is only in the other players. The game is given by the at most $\xi n^{\xi}$ payoff values, each written with $U$ bits. For a mixed profile $\delta = (\delta_1, \dots, \delta_n)$ with $\delta_j \in \Delta([\xi])$, let $x \sim \delta_{-i}$ denote the partition induced by independent draws of the other players. A mixed profile $\delta$ is an *$\varepsilon$-Nash equilibrium* (well supported) if for all $i \in [n]$ and $\ell, \ell' \in [\xi]$,

$$
\mathbb E_{x \sim \delta_{-i}}\, u^i_\ell(x) > \mathbb E_{x \sim \delta_{-i}}\, u^i_{\ell'}(x) + \varepsilon \implies \delta_i(\ell') = 0 .
$$

Then (Theorem 2) there is a function $g$ such that for every $\varepsilon > 0$ an $\varepsilon$-Nash equilibrium of an anonymous game with $n$ players and $\xi$ strategies can be computed in time $n^{g(\xi, 1/\varepsilon)} \cdot U$. In particular, for every fixed $\xi$ this is a polynomial-time approximation scheme for well-supported, and hence for approximate, mixed Nash equilibria.

## Expansion

The proof rests on two facts. First (Lemmas 3 and 4), expected payoffs in an anonymous game depend only on the distribution of the sum $\sum_{j \ne i} X_j$ of the other players' independent random unit vectors, and change by at most twice the total variation distance when this distribution changes; hence if $X$ is a Nash equilibrium, $Y$ has supports contained in those of $X$, and $\|\sum_{j \ne i} X_j - \sum_{j \ne i} Y_j\|_{TV} \le \varepsilon$ for all $i$, then $Y$ is a $4\varepsilon$-Nash equilibrium. Second (Theorem 3, from the authors' earlier work), every list of $n$ distributions on $[\xi]$ can be rounded to distributions whose probabilities are integer multiples of $1/(2\xi z)$, never creating new support, so that the sum of the corresponding independent unit vectors, and each sum with one summand removed, moves by $O(f(\xi) \log z / z^{1/5})$ in total variation, with a bound independent of $n$.

Taking $z$ of order $(f(\xi)/\varepsilon)^6$ yields a discretized $O(\varepsilon)$-Nash equilibrium. The algorithm then guesses how many players use each of the at most $K \le 2^{\xi}(f(\xi)/\varepsilon)^{6\xi}$ discretized mixed strategies, at most $(n + 1)^{K - 1}$ guesses in all. For each guess $\theta$ it decides by a maximum-flow computation whether the players can be assigned to the discretized strategies in these numbers so that each player's strategy is a $\delta$-best response: in the bipartite graph between players and discretized strategies, player $i$ is joined to $\sigma$ when $\theta_\sigma > 0$ and $\sigma$ is a $\delta$-best response for player $i$ against the partition $\theta$ with one unit removed from $\theta_\sigma$ (removing player $i$'s own summand), the edge from $\sigma$ to the sink has capacity $\theta_\sigma$, and all other capacities are $1$. Expected payoffs against a discretized profile are computed exactly by dynamic programming over the partitions.

Key unstated prerequisites needed before this node is ready for formalization:

- Anonymous games, mixed profiles as independent random unit vectors in $\mathbb R^{\xi}$, and well-supported approximate equilibria.
- The total-variation bound on payoff differences (Lemma 3) and its consequence for approximate equilibria (Lemma 4).
- The rounding theorem for sums of independent multinomial random vectors with an $n$-independent total-variation bound (Theorem 3).
- The maximum-flow formulation that tests whether a guessed histogram of discretized strategies can be assigned to the players.
- Exact dynamic programming for expected payoffs against independent discretized strategies.

## Depends on

- [Nash's theorem](../exists-is-mixed-nash.md)

## Proof depends on

- [Nash's theorem](../exists-is-mixed-nash.md)

## Sources

- Constantinos Daskalakis and Christos H. Papadimitriou, "Approximate Nash equilibria in anonymous games", *Journal of Economic Theory* 156, 2015, 207–245, [https://doi.org/10.1016/j.jet.2014.02.002](https://doi.org/10.1016/j.jet.2014.02.002) (Section 2 for anonymous games and $\varepsilon$-Nash equilibria; Theorem 2; Lemmas 3 and 4; Theorem 3 in Section 4.1; the proof of Theorem 2 in Section 4.2).
