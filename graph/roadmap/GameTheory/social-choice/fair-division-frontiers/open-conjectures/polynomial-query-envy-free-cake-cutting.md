# Polynomial query complexity of envy-free cake cutting

Is there a deterministic Robertson–Webb protocol that finds an envy-free allocation of the cake among $n$ agents using a number of queries bounded by a polynomial in $n$? The known lower bound is $\Omega(n^2)$, while the only bounded protocol for all $n$ uses a tower of exponentials in $n$.

The cake is $[0,1]$. Each of $n\ge2$ agents has a valuation $V_i$, a nonatomic probability measure on $[0,1]$. A protocol accesses valuations only through Robertson–Webb queries: evaluation queries $\mathrm{eval}_i(x,y)=V_i([x,y])$ and cut queries $\mathrm{cut}_i(x,\alpha)$, returning the least $y\ge x$ with $V_i([x,y])=\alpha$, for $0\le\alpha\le V_i([x,1])$. An allocation gives agent $i$ a finite union $A_i$ of intervals, the $A_i$ having disjoint interiors and covering $[0,1]$; pieces need not be contiguous. It is envy-free if $V_i(A_i)\ge V_i(A_j)$ for all $i,j$.

Let $\mathrm{EF}(n)$ be the least $Q$ such that some deterministic protocol outputs an envy-free allocation for every profile of $n$ valuations using at most $Q$ queries. The question asks whether $\mathrm{EF}(n)\le n^{c}$ for some constant $c$ and all $n\ge2$; more broadly, it asks for the growth of $\mathrm{EF}(n)$.

## What would settle it

A protocol with $n^{O(1)}$ queries settles it positively. A lower bound on $\mathrm{EF}(n)$ that grows faster than every polynomial settles it negatively.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Procaccia proves $\mathrm{EF}(n)=\Omega(n^2)$. Aziz and Mackenzie give the first bounded protocol for all $n$, with at most $n^{n^{n^{n^{n^{n}}}}}$ queries. For $n=2$ cut and choose uses two queries, and for $n=3$ the Selfridge–Conway protocol is bounded. If pieces must be single intervals, no finite protocol exists for $n\ge3$ (Stromquist), so contiguity is excluded here.

Aziz (arXiv:2611.30002v1, an unrefereed November 2026 preprint) claims a deterministic protocol that finds a complete envy-free allocation for arbitrary nonatomic valuations, with disconnected pieces allowed, using $O(n^6\log n)$ Robertson–Webb queries in the worst case; this would answer the question positively. As of 2026-12-12, no refereed acceptance is verified, and this page does not rely on it.

## Depends on

- [Cake cutting in the Robertson-Webb query model](../../cake-cutting-in-the-robertson-webb-query-model.md)

## Proof depends on

None.

## Background

- [Envy-free cake cutting requires Omega(n^2) queries](../envy-free-cake-cutting-query-complexity/envy-free-cake-cutting-quadratic-lower-bound.md)
- [A discrete and bounded envy-free cake cutting protocol for any number of agents](../envy-free-cake-cutting-query-complexity/bounded-envy-free-cake-cutting-protocol.md)
- [No finite protocol finds contiguous envy-free divisions for three or more agents](../envy-free-cake-cutting-query-complexity/no-finite-protocol-contiguous-envy-free.md)

## Sources

- Haris Aziz and Simon Mackenzie, "A Discrete and Bounded Envy-Free Cake Cutting Protocol for Any Number of Agents", *FOCS 2016*; arXiv:1604.03655v2, https://arxiv.org/abs/1604.03655v2 (poses closing the gap as open).
- Ariel D. Procaccia, "Thou Shalt Covet Thy Neighbor's Cake", *IJCAI 2009*.
- Walter Stromquist, "Envy-Free Cake Divisions Cannot Be Found by Finite Protocols", *Electronic Journal of Combinatorics* 15 (2008).
- Haris Aziz, "A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting", arXiv:2611.30002v1 (2026), https://arxiv.org/abs/2611.30002v1 (unrefereed preprint).
