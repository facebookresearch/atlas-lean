# Totally mixed Nash equilibria are the positive profiles with equal pure-strategy costs

Let $G$ be a finite game with player set $I$, finite nonempty pure strategy sets $S_i$ and real costs $c_i$. For a player $i$ and a pure strategy $a \in S_i$, let $C_i(x; a)$ be the [deviation-cost polynomial](expected-cost-and-deviation-cost-polynomials-of-a-finite-game.md)

$$C_i(x; a) = \sum_{s \,:\, s_i = a} c_i(s) \prod_{j \ne i} x_{j, s_j},$$

the expected cost to $i$ of playing $a$ when every other player $j$ plays the weights $x_j$. A vector $x = (x_i(a))_{i, a}$ of real numbers is the profile of weights of a [totally mixed Nash equilibrium](totally-mixed-nash-equilibrium.md) of $G$ if and only if

1. $x_i(a) > 0$ for every player $i$ and every $a \in S_i$,
2. $\sum_{a \in S_i} x_i(a) = 1$ for every player $i$, and
3. $C_i(x; a) = C_i(x; b)$ for every player $i$ and all $a, b \in S_i$.

## Sources

- Ruchira S. Datta, "Universality of Nash Equilibria", Mathematics of Operations Research 28(3) (2003), 424–432; numbering of arXiv:math/0301001, §2, the condition for a totally mixed Nash equilibrium with equation (1). The source states it for payoffs and requires every pure strategy's probability to lie strictly between $0$ and $1$, so it covers only players with at least two pure strategies; the statement above also allows a player with a single pure strategy, played with probability $1$.
