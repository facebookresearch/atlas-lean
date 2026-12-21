# Routing balance in a closed queueing network

Let $N\ge 1$ and let $P=(p_{ij})_{i,j=1}^N$ be the row-stochastic routing matrix of a closed network: after service at station $i$, a customer goes to station $j$ with probability $p_{ij}$. The closed traffic equations for the row vector $\Lambda$ of relative traffic rates are

$$
\Lambda_i=\sum_{j=1}^N\Lambda_jp_{ji},\qquad i=1,\ldots,N.
$$

Equivalently, $\Lambda P=\Lambda$, so a strictly positive solution becomes a stationary probability vector of the routing chain on division by $\sum_j\Lambda_j$. If $P$ is irreducible, there is a strictly positive solution and any two strictly positive solutions differ by a positive scalar. No aperiodicity is needed.

## Depends on

- [Stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Irreducible stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Stationary distribution](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md)

## Proof depends on

- [Stationary law from a return cycle](../../markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/stationary-law-from-a-return-cycle.md): a finite irreducible routing chain has a unique strictly positive stationary probability vector.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, lecture notes, Eindhoven University of Technology, January 5, 2017, [§7.2 and §7.6, equation (7.12) and Remark 7.9](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), for Markov routing, the closed traffic equations and their scale convention.
- H. Daduna, *Stochastic Networks with Product Form Equilibrium*, *Handbook of Statistics* 19 (2001), [Definition 2.9 and Theorem 2.10, equation (4), pp. 315–316](https://doi.org/10.1016/S0169-7161(01)19013-9), for irreducible closed routing and the unique probability solution of the traffic equation.
- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., AMS (2017), [§1.5, Corollary 1.17 and its proof, and Proposition 1.19](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf), for the one-dimensional solution space and positivity for an irreducible finite chain without aperiodicity.
