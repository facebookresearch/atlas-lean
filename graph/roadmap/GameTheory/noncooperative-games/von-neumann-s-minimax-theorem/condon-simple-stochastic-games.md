# Condon: simple stochastic games are in NP ∩ coNP

In a simple stochastic game a token moves on a graph, steered by a maximizer, a minimizer and fair coin flips, and the maximizer wins only if it reaches the 1-sink; plays that never end count as wins for the minimizer. Deciding whether the value is at least a given number lies in NP ∩ coNP.

**Theorem (Condon, 1992).** A simple stochastic game is a finite directed graph whose non-sink vertices are partitioned into MAX, MIN and AVERAGE vertices, together with a start vertex, a $0$-sink and a $1$-sink; each edge leaving an AVERAGE vertex carries a rational probability, and these probabilities sum to $1$ at each AVERAGE vertex. A token starts at the start vertex and is moved along an edge chosen by player MAX at MAX vertices, by player MIN at MIN vertices, and at random according to the edge probabilities at AVERAGE vertices. The game ends when a sink is reached; MAX wins if the token reaches the $1$-sink, and MIN wins otherwise, that is, if the token reaches the $0$-sink or the game never ends. The value of the game is the probability that MAX wins when both players play optimally, and both players have optimal positional (memoryless, deterministic) strategies. For games in which every non-sink vertex has exactly two outgoing edges and every AVERAGE vertex moves to each successor with probability $\frac12$, the problem of deciding, given such a game and a rational number $\beta$, whether its value is at least $\beta$ lies in $\mathrm{NP} \cap \mathrm{coNP}$. Condon's reduction from games with arbitrary rational probabilities to this form is polynomial in the probability denominators rather than in their bit length; Zwick and Paterson modified it into a polynomial-time reduction, so the decision problem for general simple stochastic games is in $\mathrm{NP} \cap \mathrm{coNP}$ as well.

## Expansion

A standard way to see membership uses the positional optimal strategies as certificates. If MAX fixes a positional strategy, the game becomes a Markov decision process in which MIN minimizes the probability of reaching the $1$-sink, with nontermination counted for MIN; the optimal probabilities of such a reachability problem are computed in polynomial time by linear programming. A positional optimal strategy of MAX therefore certifies that the value is at least $\beta$, and a positional optimal strategy of MIN, together with the analogous maximization problem for MAX, certifies that it is below $\beta$.

When the game halts with probability $1$ under all strategies, the vector of vertex values is the unique solution of the equations $v(u) = \max_{(u,w)} v(w)$ at MAX vertices, $v(u) = \min_{(u,w)} v(w)$ at MIN vertices, $v(u) = \sum_{(u,w)} p(u,w) v(w)$ at AVERAGE vertices, $v = 1$ at the $1$-sink and $v = 0$ at the $0$-sink. Without the halting assumption these equations can have several solutions, which is why nontermination has to be assigned to one of the players. The polynomial reduction of Zwick and Paterson replaces each vertex of larger outdegree by a binary tree, and each AVERAGE vertex with probabilities $p/q$ and $(q-p)/q$ by a gadget of fair AVERAGE vertices that reads off the binary digits of $p$ and $q - p$, whose size is proportional to the bit length of $q$.

Key unstated prerequisites needed before this node is ready for formalization:

- Simple stochastic games, the winning condition that assigns nonterminating plays to MIN, and the existence of optimal positional strategies for both players.
- Polynomial-time linear programming for reachability probabilities in finite Markov decision processes.
- The value equations for games that halt with probability $1$ and the uniqueness of their solution.
- The binary-expansion gadget simulating rational transition probabilities by fair coin flips.

## Depends on

None.

## Proof depends on

None.

## Sources

- Anne Condon, "The complexity of stochastic games", *Information and Computation* 96(2), 1992, 203–224, [https://doi.org/10.1016/0890-5401(92)90048-K](https://doi.org/10.1016/0890-5401%2892%2990048-K) (main theorem, as restated in Section 6 of the next source).
- Uri Zwick and Mike Paterson, "The complexity of mean payoff games on graphs", *Theoretical Computer Science* 158(1–2), 1996, 343–359, [https://doi.org/10.1016/0304-3975(95)00188-3](https://doi.org/10.1016/0304-3975%2895%2900188-3) (Section 6, restating Condon's results with the winning condition, describing the polynomial reduction to the restricted form, and Theorem 6.1 on the value equations of games that halt with probability $1$, with proof attributed to Condon).
