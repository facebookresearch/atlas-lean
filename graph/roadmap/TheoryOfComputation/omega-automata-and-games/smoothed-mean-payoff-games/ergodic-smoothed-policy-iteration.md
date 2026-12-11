# Smoothed policy iteration on ergodic mean-payoff game graphs

Fix a deterministic two-player turn-based mean-payoff game graph with $n$ vertices and $m$ edges, with a move at every vertex. Suppose the graph is ergodic: for every assignment of real rewards to the edges, the game value is independent of the starting vertex. Sample the edge rewards independently. For some $\phi>0$, each reward law has mean in $[-1,1]$, standard deviation at most $1/\phi$, and a Lebesgue density bounded by $\phi$.

The greedy all-switches policy-iteration algorithm with increasing discount factor solves the sampled mean-payoff game: it finds optimal positional policies for Max and Min. A positional policy chooses an outgoing edge at each vertex owned by its player. The two policies guarantee the game value from each initial vertex against any opposing strategy, from below for Max and from above for Min; the payoff is the lower limit of the prefix averages of the realized rewards. There is a polynomial $p$, uniform over these graphs and reward laws, such that for every $0<\varepsilon\le1$, the iteration count $N$ satisfies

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

- Bruno Loff and Mateusz Skomra, [*Smoothed Analysis of Deterministic Discounted and Mean-Payoff Games*](https://doi.org/10.4230/LIPIcs.ICALP.2024.147), ICALP 2024, §1.2 (solving a game), Theorem 2 (input laws), and §2, Theorem 10 and the sentence immediately following it (mean-payoff case and iteration tail).
