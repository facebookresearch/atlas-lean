# Bipartisan set of a tournament game

The symmetric zero-sum game in which two parties each pick an alternative and the majority-preferred one wins has a unique optimal mixed strategy; its support, the bipartisan set, always has an odd number of elements.

**Setting.** Let $A$ be a finite set with $m\ge 1$ elements and $T$ a tournament on $A$. The tournament game is the two-player zero-sum game with strategy set $A$ for both players and payoff matrix

$$
G(a,b)=\begin{cases}1 & a\,T\,b,\\ -1 & b\,T\,a,\\ 0 & a=b.\end{cases}
$$

$G$ is skew-symmetric, so the game is symmetric with value $0$.

**Theorem (Laffond, Laslier and Le Breton 1993).** The tournament game has a unique Nash equilibrium. It is symmetric, $(p^*,p^*)$, and the support

$$
\mathrm{BP}(T)=\{a\in A: p^*(a)>0\}
$$

has odd cardinality. Moreover $p^*$ is the unique mixed strategy guaranteeing expected payoff at least $0$ against every pure strategy.

**Conventions.** If $T$ has a Condorcet winner $w$, then $\mathrm{BP}(T)=\{w\}$. For $m=1$ the game is trivial and $\mathrm{BP}(T)=A$. The bipartisan set is contained in the uncovered set of $T$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Note that equilibria of a symmetric zero-sum game are pairs of optimal strategies, and optimal strategies of a skew-symmetric game are the strategies with nonnegative payoff against every pure strategy.
- Show that any optimal strategy makes every strategy in its support earn exactly $0$, and restrict $G$ to the support.
- Use that a skew-symmetric matrix with off-diagonal entries $\pm1$ has odd determinant when its order is even, hence odd order supports carry a one-dimensional kernel, to prove uniqueness and odd support size.

## Sources

- Laffond, G., Laslier, J.-F., Le Breton, M. (1993). [The Bipartisan Set of a Tournament Game](https://doi.org/10.1006/game.1993.1010). Games and Economic Behavior 5, 182-201.
