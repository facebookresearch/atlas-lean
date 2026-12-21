# No equilibrium distance exceeds the price of one link plus one

On a finite vertex set let each player pay a nonnegative real price $a$ for each link it buys,
plus its distances to all players in the undirected network. An unreachable vertex contributes
infinite cost. If no unilateral change of purchases decreases cost, all vertex pairs are
reachable and the distance between any two vertices is at most $a+1$. In particular, if $a<1$
the network is complete, and if $a<2$ every pair is at distance at most two.

## Sources

- Tardos and Wexler, [author-hosted chapter](http://www.cs.cornell.edu/people/eva/agtchap19.pdf), *Algorithmic Game Theory* (2007), §19.2.2, discussion after Theorem 19.3 (uniqueness below price one). The general pairwise bound and the consequence below price two are proved here.
