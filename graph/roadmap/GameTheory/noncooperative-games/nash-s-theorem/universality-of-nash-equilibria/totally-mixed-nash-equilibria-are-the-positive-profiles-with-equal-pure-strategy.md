# Totally mixed Nash equilibria are the positive profiles with equal pure-strategy costs

Let $G$ be a finite game as above and let $C_i(x; a)$ denote the expected cost to player $i$ of the pure strategy $a \in S_i$ when the other players play the mixed profile $x_{-i}$. A vector $x = (x_i(a))_{i, a}$ is a totally mixed Nash equilibrium of $G$ if and only if

1. $x_i(a) > 0$ for all $i$ and $a \in S_i$,
2. $\sum_{a \in S_i} x_i(a) = 1$ for every $i$, and
3. for every player $i$ and all $a, b \in S_i$, $C_i(x; a) = C_i(x; b)$.

## Depends on

- [Totally mixed Nash equilibrium](totally-mixed-nash-equilibrium.md)

## Proof depends on

- [Support characterization of mixed best responses](../support-characterization-of-mixed-best-responses.md)

## Sources

- Ruchira S. Datta, "Universality of Nash Equilibria", Mathematics of Operations Research 28(3) (2003), 424–432; numbering of arXiv:math/0301001, §2, the condition for a totally mixed Nash equilibrium with equation (1). The source states it for payoffs and requires every pure strategy's probability to lie strictly between $0$ and $1$, so it covers only players with at least two pure strategies; the statement above also allows a player with a single pure strategy, played with probability $1$.
