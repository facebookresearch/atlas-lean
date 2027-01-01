# Totally mixed Nash equilibria are the positive profiles with equal pure-strategy costs

Let $G$ have a finite set $I$ of players, finite nonempty pure strategy sets $S_i$ and costs $c_i : \prod_{j \in I} S_j \to \mathbb{R}$. For real weights $x = (x_i(a))_{i \in I,\,a \in S_i}$, put

$$
C_i(x; a) = \sum_{s \in \prod_{j \in I} S_j :\, s_i = a} c_i(s) \prod_{j \ne i} x_j(s_j).
$$

When the weights are probability vectors, this is player $i$'s expected cost of playing $a$ while the other players choose independently according to their weights. The weights $x$ describe a totally mixed Nash equilibrium of $G$ (every pure strategy has positive probability and no player can lower their expected cost by changing their own mixed strategy) if and only if

1. $x_i(a) > 0$ for all $i$ and $a \in S_i$,
2. $\sum_{a \in S_i} x_i(a) = 1$ for every $i$, and
3. for every player $i$ and all $a, b \in S_i$, $C_i(x; a) = C_i(x; b)$.

## Sources

- Ruchira S. Datta, "Universality of Nash Equilibria", Mathematics of Operations Research 28(3) (2003), 424–432; numbering of arXiv:math/0301001, §2, the condition for a totally mixed Nash equilibrium with equation (1). The source states it for payoffs and requires every pure strategy's probability to lie strictly between $0$ and $1$, so it covers only players with at least two pure strategies; the statement above also allows a player with a single pure strategy, played with probability $1$.
