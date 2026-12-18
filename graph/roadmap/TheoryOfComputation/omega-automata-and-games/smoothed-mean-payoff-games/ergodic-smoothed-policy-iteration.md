# Smoothed policy iteration on ergodic mean-payoff game graphs

Fix a deterministic two-player turn-based mean-payoff game graph with $n$ vertices and $m$ edges, with a move at every vertex. Suppose the graph is ergodic: for every assignment of real rewards to the edges, the game value is independent of the starting vertex. Sample the edge rewards independently. For some $\phi>0$, each reward law has mean in $[-1,1]$, standard deviation at most $1/\phi$, and a Lebesgue density bounded by $\phi$.

Loff and Skomra's `IncreasingDiscountPI` (Figure 12 of the full version) starts with any pair of positional policies and $\gamma=0$. A positional policy chooses one outgoing edge at each vertex owned by its player. At each pass the procedure first sets $\gamma\leftarrow(1+\gamma)/2$, then runs greedy all-switches discounted policy iteration (`DiscountedPI`) at that discount, starting from the current policies. It applies Figure 12's value-and-bias test to the returned policies: the candidate scalar $\lambda$ and bias vector $u$ must satisfy the ergodic equation of the original two-player game. At each vertex $i$, $\lambda+u_i$ must equal the maximum of $r_{ij}+u_j$ over outgoing edges $(i,j)$ at a Max vertex, or the minimum at a Min vertex, where $r_{ij}$ is the sampled reward. If the test succeeds, the procedure returns the policies; otherwise it continues from them.

The returned policies guarantee the game value from every initial vertex, from below for Max and from above for Min, for the lower limit of the prefix-average rewards. Let $N$ count the policy-switching iterations of **both** players across all calls to `DiscountedPI`, not just the outer discount updates. There is a polynomial $p$, uniform over these graphs and reward laws, such that for every $0<\varepsilon\le1$,

$$
\Pr\!\left(N>p(n,m,\phi,1/\varepsilon)\right)\le\varepsilon.
$$

The probability is over the edge rewards. It bounds the iteration count, not the probability that the policies are correct.

## Depends on

- [Ergodic mean-payoff game graphs](ergodic-game-graphs.md)
- [Independent edge rewards in the ergodic smoothed model](independent-edge-rewards.md)
- [Arenas and positional strategies](../muller-rabin-and-streett-games/arenas-strategies-and-memory-structures.md)

## Proof depends on

- [Conditioning and discount selection in the ergodic proof](ergodic-proof-ingredients.md)

## Sources

- Bruno Loff and Mateusz Skomra, [*Smoothed Analysis of Deterministic Discounted and Mean-Payoff Games*](https://doi.org/10.4230/LIPIcs.ICALP.2024.147), ICALP 2024, §1.2 (solving a game), Theorem 2 (input laws), and §2 (ergodic equation; Theorem 10 and the following sentence on the iteration bound).
- Loff and Skomra, [full version, arXiv:2402.03975v1](https://arxiv.org/abs/2402.03975v1), §6.2, Figures 10–12 (switches, discounted policy iteration and its increasing-discount loop), Remark 6.4 and proof of Theorem 6.6 (counting switches of both players).
