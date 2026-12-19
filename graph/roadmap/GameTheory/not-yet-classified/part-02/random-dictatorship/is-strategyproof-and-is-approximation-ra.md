# Random dictatorship is strategyproof and $(2 - 2/n)$-approximate

Let $X$ be a
pseudometric space with distance $d$, and let $n \ge 1$ agents report locations in $X$. An agent's
cost for a lottery over facility locations is its expected distance to the facility, and the social
cost of a location is the sum of the agents' distances to it.
1. Random dictatorship is strategyproof: no agent lowers its cost by changing its own report while
   the other reports stay the same.
2. At every profile, its expected social cost is at most $2 - 2/n$ times the infimum of the social
   cost over the locations of $X$.
3. At every profile, its expected social cost is at most $2$ times that infimum.
4. If two points of $X$ are at positive distance, then for every $\beta \ge 0$ with
   $\beta < 2 - 2/n$ there is a profile at which its expected social cost exceeds $\beta$ times
   that infimum.
5. With three agents, random dictatorship is not weakly group strategyproof on $X$ whenever $X$
   contains points $c, u_1, u_2, u_3$ with $d(c, u_i) = 1$ for every $i$ and $d(u_i, u_j) = 2$ for
   $i \ne j$, as the center and the leaves of a star with three arms of length $1$ do.

## Sources

- derived here, for Theorem 3.1 of N. Alon, M. Feldman, A. D. Procaccia and M. Tennenholtz, *Strategyproof Approximation Mechanisms for Location on Networks*, arXiv:0907.2049v1 (2009) (the version read) (p. 6), with the tightness of its bound and the star with three arms that the remarks after it give (p. 7), which are stated there for agents on a graph, with a remark extending the bound to every metric space.
