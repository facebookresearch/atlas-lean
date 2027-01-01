# Ordered distance energy and rigid motion fibers

Let $P$ be a set of $n \ge 2$ points in the Euclidean plane. Write $\Delta(P)$ for the
number of distinct positive distances between its points. The ordered distance energy
is the cardinality of

$$
Q(P) = \{(a,b,c,d) \in P^4 : |a-b| = |c-d| > 0\}.
$$

The two ordered pairs may share endpoints or coincide. Only orientation-preserving rigid
motions are considered: identifying the plane with $\mathbb C$, these are the maps
$g(z) = uz + v$ with $u,v \in \mathbb C$ and $|u| = 1$. Put $k_g = |P \cap g(P)|$ and,
for each integer $k \ge 2$, let $G_k$ consist of the motions with $k_g \ge k$.

Each quadruple in $Q(P)$ determines exactly one such motion with $g(a)=c$ and $g(b)=d$.
The set $G_2$ is finite, and each $g \in G_2$ has exactly $k_g(k_g-1)$ quadruples in
its fiber. In particular,

$$
\Delta(P)\,|Q(P)| \ge n^2(n-1)^2,
\qquad
|Q(P)| = \sum_{g\in G_2} k_g(k_g-1) = \sum_{k=2}^{n}(2k-2)|G_k|.
$$

## Depends on

- [Distance set of a finite point set](../../../../part-01/distinct-and-unit-distances/distance-set.md)
- [Number of distinct distances](../../../../part-01/distinct-and-unit-distances/distinct-distances.md)

## Proof depends on

- [Cauchy–Schwarz for finite sums](../../../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)
- [The circle acts by real-linear isometries](../../../../../../Analysis/complex-analysis/rotations-by-unit-complex-numbers/the-circle-acts-by-real-linear-isometries.md)

## Related topics

- [Erdős problem 95: energy of distance multiplicities](../../../../part-03/energy-of-distance-multiplicities/distance-energy-bound-holds.md) bounds the sum of squared **unordered** pair counts by $C_\varepsilon n^{3+\varepsilon}$ for each $\varepsilon>0$.

## Sources

- The statement and proof are derived here. For context: L. Guth and N. H. Katz,
  [*On the Erdős distinct distances problem in the plane*](https://doi.org/10.4007/annals.2015.181.1.2),
  *Annals of Mathematics* 181 (2015), 155–190, in the numbering of arXiv:1011.4105v3,
  §2, Lemmas 2.1 and 2.4 and Proposition 2.3 (not read; unverified).
