# Strict dominance by a mixed strategy

Let $G$ be a [strategic game](../../../not-yet-classified/part-02/strategic-game/strategic-game.md) with a finite set $I$ of players, in which each player $j$ has a nonempty finite set $S_j$ of pure strategies and a real payoff $u_j(s)$ at each pure profile $s = (s_j)_{j \in I}$; write $c_j = -u_j$ for player $j$'s cost. Fix a player $i$, a pure strategy $a \in S_i$, a mixed strategy $q$ of player $i$ (weights $q(b) \ge 0$ for $b \in S_i$ with $\sum_{b \in S_i} q(b) = 1$), and subsets $R_j \subseteq S_j$ for every player $j$, by default $R_j = S_j$. For a pure profile $s$ and $b \in S_i$, write $(b, s_{-i})$ for $s$ with player $i$'s strategy replaced by $b$. Then $a$ is *strictly dominated by $q$ relative to $R$* if

$$
\sum_{b \in S_i} q(b)\, c_i(b, s_{-i}) < c_i(a, s_{-i})
$$

for every pure profile $s$ with $s_j \in R_j$ for all $j \neq i$. The set $R_i$ plays no role: neither $a$ nor the strategies that $q$ weights need lie in it. If $R_j$ is empty for some $j \neq i$, no profile qualifies and the condition holds for every $a$ and $q$. With every $R_j = S_j$, $q$ beats $a$ in expected cost against every pure profile of the other players.

## Sources

- Eva Tardos and Vijay V. Vazirani, "Basic Solution Concepts and Computational Issues", in Noam Nisan, Tim Roughgarden, Eva Tardos and Vijay V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge University Press, 2007, §1.2.1 (costs $c_i = -u_i$), §1.3.1 (dominant strategies) and §1.3.4 (mixed strategies as probability distributions over a player's strategies), pp. 9–11 and 13.
