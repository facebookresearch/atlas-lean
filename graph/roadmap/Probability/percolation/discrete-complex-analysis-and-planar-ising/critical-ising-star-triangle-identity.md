# Critical Ising star–triangle identity on an isoradial graph

In an isoradial star–triangle move, summing the central spin of the critical Ising star gives the critical Ising triangle weight times a factor independent of the three retained spins.

Let $G$ be an [isoradial graph](isoradial-graph-and-rhombic-lattice.md). Replace the three edges $e_1,e_2,e_3$ from a degree-three vertex to its three neighbors by a triangle, by flipping the corresponding three rhombi. Write $e'_i$ for the triangle edge opposite neighbor $i$. For an edge $e$ in either embedding, write $\theta_e$ for the rhombus half-angle at the endpoints of $e$. The dimensionless critical coupling is

$$
K(\theta_e)=\frac12\log\frac{1+\sin\theta_e}{\cos\theta_e}.
$$

There is a constant $R>0$, depending on the local geometry but not on the spins $s_1,s_2,s_3\in\{-1,+1\}$, such that

$$
\sum_{s_0\in\{-1,+1\}}\exp\!\left(s_0\sum_{i=1}^3 K(\theta_{e_i})s_i\right)
=R\exp\!\left(K(\theta_{e'_1})s_2s_3+K(\theta_{e'_2})s_1s_3+K(\theta_{e'_3})s_1s_2\right).
$$

## Depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)
- [Degree of a vertex](../../../GraphTheory/random-graphs/random-walks-on-infinite-graphs/vertex-degree.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Isoradial graph and rhombic lattice](isoradial-graph-and-rhombic-lattice.md)

## Sources

- C. Boutillier, B. de Tilière, and K. Raschel, *The $Z$-invariant Ising model via dimers*, Probab. Theory Relat. Fields 174 (2019), 235–305, [arXiv:1612.09082v2](https://arxiv.org/abs/1612.09082v2), §2.2.1 and Fig. 5 for the move, and §2.2.2, Eq. (2) at $k=0$ and the preceding spin-independent-weight formulation of Baxter's Ising Yang–Baxter equations, pp. 10–12 of the authors' version.
