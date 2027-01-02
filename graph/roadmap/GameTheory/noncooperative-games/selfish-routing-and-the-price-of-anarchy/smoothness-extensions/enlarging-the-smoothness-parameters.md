# Enlarging the smoothness parameters

Let $N$ be a finite set of players with decidable equality, possibly empty. Let each player $i \in N$ have a set $A_i$ of strategies; the sets $A_i$ are arbitrary: they may differ between players, and may be infinite or empty. A profile is a family $s = (s_j)_{j \in N}$ with $s_j \in A_j$ for each $j$, and $(t_i, s_{-i})$ is the profile $s$ with the strategy of player $i$ replaced by $t_i$. A game on these strategy sets gives each player $i$ a real cost $c_i(s)$ at each profile $s$; its social cost is $C(s) = \sum_{i \in N} c_i(s)$, and for real numbers $\lambda$ and $\mu$ it is $(\lambda, \mu)$-smooth ([Smooth game](../../no-regret-dynamics/is-smooth.md)) if $\sum_{i \in N} c_i(t_i, s_{-i}) \le \lambda\, C(t) + \mu\, C(s)$ for all profiles $s$ and $t$. For $N = \varnothing$ both sides are zero. No sign condition is imposed on $\lambda$ or $\mu$.

Suppose every cost is nonnegative: $c_i(s) \ge 0$ for every player $i$ and every profile $s$. If the game is $(\lambda, \mu)$-smooth and $\lambda'$ and $\mu'$ are real numbers with $\lambda \le \lambda'$ and $\mu \le \mu'$, then the game is $(\lambda', \mu')$-smooth.

## Sources

- S. Merten, A. Bagnall and G. Stewart, "Verified Learning Without Regret: From Algorithmic Game Theory to Distributed Systems with Mechanized Complexity Guarantees", Programming Languages and Systems (ESOP 2018), Lecture Notes in Computer Science 10801, Springer, 2018, pp. 561–588, <https://link.springer.com/chapter/10.1007/978-3-319-89884-1_20>: Section 4, Definition 1 (smoothness, for players who share one strategy set), p. 570, and Section 4.1, p. 572 (smoothness still holds when $\lambda$ and $\mu$ are replaced by larger values; the linked theorem assumes nonnegative costs).
- T. Roughgarden, "Intrinsic Robustness of the Price of Anarchy", Journal of the ACM 62(5), 2015, Article 32, Definition 2.1 (the smoothness inequality) (not read; unverified).
