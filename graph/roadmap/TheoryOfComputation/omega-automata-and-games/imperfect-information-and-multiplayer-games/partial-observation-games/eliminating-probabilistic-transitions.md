# Eliminating probabilistic transitions in one-sided turn-based games

Let $G$ be a finite turn-based stochastic game with rational transition probabilities. Player 2 observes each state exactly, and player 1 has an observation partition. There is an effective reduction to a finite **deterministic** turn-based game $G'$ with player 2 still fully informed. The old states embed in $G'$. For a Borel objective $E$ on the original state sequences, the new objective $E'$ reads the projection onto the original states. A parity objective can keep the same number of priorities.

The reduction preserves thresholds in both directions. Fix an original initial state $s$, a real threshold $q$, and a comparison $\mathrel{\bowtie}$ equal to $>$ or $\geq$. In $G$ there exists a randomized observation-based strategy $\sigma$ for player 1 such that $\Pr_s^{\sigma,\pi}(E)\mathrel{\bowtie}q$ for **every** randomized observation-based strategy $\pi$ of player 2 if and only if the corresponding condition holds in $G'$ for $E'$ from the embedded state. In particular this covers both $>0$ and $\geq 1$.

## Proof sketch

The source first separates action selection from probabilistic transitions and writes each chance distribution as a uniform choice among $n$ indexed positions, allowing a successor to occur more than once. At a chance state $u$, player 2 picks an index $i$; at the resulting state $(u,i)$, player 1 picks an index $j$ without observing $i$. The next state is the successor in position $(i+j)\bmod n$. The states $(u,i)$ have the same observation for player 1 as $u$. Either player's uniform index choice makes the selected position uniform, independently of the other player's distribution on indices.

For example, Figure 7 uses the list $(v_0,v_1,v_1)$: a uniform index gives probabilities $1/3$ and $2/3$, even though there are only two distinct successors.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)
- [Turn-based games](plays-strategies-and-winning/turn-based.md)
- [Deterministic transitions](plays-strategies-and-winning/deterministic.md)
- [Complete observation for player 2](plays-strategies-and-winning/complete-observation-2.md)
- [Observation-based strategies of player 1](plays-strategies-and-winning/observation-based.md)
- [Observation-based strategies of player 2](plays-strategies-and-winning/observation-based-2.md)
- [Probability laws of plays](plays-strategies-and-winning/play-law-2.md)
- [Parity objectives](plays-strategies-and-winning/parity.md)

## Proof depends on

- [Preparing and simulating chance states](preparing-and-simulating-chance-states.md)

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, [“Randomness for free”](https://doi.org/10.1016/j.ic.2015.06.003), *Information and Computation* 245 (2015), 3–16. [arXiv:1006.0673v3](https://arxiv.org/abs/1006.0673v3), §3 (objective projection and threshold preservation), §3.1 (normal forms), and §3.3, Theorem 5, the one-sided turn-based case with player 2 fully informed, and Figure 7.
