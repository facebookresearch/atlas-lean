# Edmonds-Pruhs lower bound for proportional cake cutting

In the Robertson-Webb query model, every deterministic protocol that guarantees each of $n$ players a piece worth a fixed fraction of a fair share must, in the worst case, make on the order of $n\log n$ queries.

**Setting.** The cake is $[0,1]$; each of $n\ge 2$ players $i$ has a probability measure $\mu_i$ on $[0,1]$ absolutely continuous with respect to Lebesgue measure. A protocol learns about valuations only through the queries

- $\mathrm{Eval}_i(x,y)$, returning $\mu_i([x,y])$ for $0\le x\le y\le 1$;
- $\mathrm{Cut}_i(x,\alpha)$, returning a point $y\ge x$ with $\mu_i([x,y])=\alpha$, for $0\le\alpha\le\mu_i([x,1])$.

At termination each player receives a finite union of intervals, the pieces being disjoint up to endpoints. For $a\ge 1$ the protocol is $1/a$-proportional if every player always receives value at least $1/(an)$ in his own measure.

**Theorem (Edmonds and Pruhs 2011).** For every fixed $a\ge 1$ there is $\kappa_a>0$ such that every deterministic $1/a$-proportional Robertson-Webb protocol for $n$ players makes at least $\kappa_a\,n\log n$ queries on some valuation profile.

**Conventions.** Exact proportionality is $a=1$. The bound is tight up to constants: the Even-Paz divide-and-conquer protocol is proportional with $O(n\log n)$ queries.

## Expansion

- Reduce to a single-player search: find a piece that is rich (value about $1/(an)$) and thin (width about $1/n$).
- Build an adversary hiding each player's mass in a hierarchy of nested intervals, so that finding a rich thin piece costs $\Omega(\log n)$ queries for that player.
- Since the pieces are disjoint, a constant fraction of them must be thin, so the protocol solves the search for a constant fraction of players.
- Summing over these players gives $\Omega(n\log n)$ queries.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Edmonds, K. Pruhs, Cake cutting really is not a piece of cake, ACM Transactions on Algorithms 7 (2011), 1–12: [doi:10.1145/2000807.2000819](https://doi.org/10.1145/2000807.2000819).
