# Ergodic mean-payoff game graphs

Fix a nonempty finite directed graph with at least one edge out of each vertex and an assignment of each vertex to Max or Min. At each step its owner chooses a successor. For a real reward assignment $r$ to the edges, the payoff of an infinite play is the lower limit of its prefix-average rewards. Write $v_r(i)$ for the game value starting from vertex $i$: the payoff Max can guarantee against Min and Min can guarantee not to exceed against Max.

The game graph, with ownership fixed, is **ergodic** if for **every** real edge-reward assignment $r$, the value is independent of the starting vertex:

$$
\forall r\in\mathbb R^E\quad\forall i,j\in V,\qquad v_r(i)=v_r(j),
$$

where $V$ and $E$ are the vertex and edge sets. Equality for just one choice of rewards is not the definition. Loff and Skomra give the example of a complete bipartite graph whose two parts are the Max and Min vertices, with edges in both directions between parts.

## Depends on

- [Quantitative games and their values](../quantitative-games/quantitative-games-and-values.md)
- [Positional determinacy of mean-payoff games](../quantitative-games/exists-positional-optimal.md) supplies the common value attained by the two players for each real reward assignment.

## Proof depends on

None.

## Sources

- Bruno Loff and Mateusz Skomra, [*Smoothed Analysis of Deterministic Discounted and Mean-Payoff Games*](https://doi.org/10.4230/LIPIcs.ICALP.2024.147), ICALP 2024, §1.1 (payoffs) and §2, p. 147:9 (ergodicity and the bipartite example).
