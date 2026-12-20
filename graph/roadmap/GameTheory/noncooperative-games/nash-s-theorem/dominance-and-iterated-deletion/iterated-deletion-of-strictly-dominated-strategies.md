# Iterated deletion of strictly dominated strategies

Let $I$ be the finite player set of a strategic game, with decidable equality on $I$. Each player $i$ has a nonempty finite set $S_i$ of pure strategies and a real payoff at every pure strategy profile.

Suppose the surviving strategies of each player $j$ form a set $X_j \subseteq S_j$. For $i \in I$ and $a \in X_i$, compare $a$ with a mixed strategy of player $i$, a probability distribution supported on $X_i$. The mixture [strictly dominates](strict-weak-and-strict-dominance-by-mixed-strategies.md) $a$ if it gives a higher expected payoff than $a$ against every pure profile of the opponents in $\prod_{j \ne i} X_j$. It *weakly dominates* $a$ if it does at least as well against every such profile and strictly better against at least one. If there are no such profiles, the strict test holds vacuously and the weak test fails.

Start with $R_i^0 = S_i$. For each integer $k \ge 0$, form $R_i^{k+1}$ for all players simultaneously by deleting from $R_i^k$ every strategy strictly dominated by some mixture, using $X_j = R_j^k$ for all $j$. Allowing the mixture to have arbitrary support in $S_i$ gives the same deletions in these strict rounds. The sets decrease by inclusion and reach the *iterated-deletion limit* $R^\infty$: for every player $i$,

$$
R_i^k = R_i^\infty \qquad \text{for all } k \ge \sum_{j \in I} (|S_j| - 1).
$$

For *iterated deletion of weakly dominated strategies*, start again with $W_i^0 = S_i$. At each round $k$, use $X_j = W_j^k$ for all $j$ and simultaneously delete every strategy weakly dominated by some mixture. This gives decreasing sets $W_i^{k+1} \subseteq W_i^k$.

## Sources

- Eva Tardos and Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues", Algorithmic Game Theory, Cambridge University Press, 2007.
- Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani, "Algorithmic Game Theory", Cambridge University Press, 2007.
