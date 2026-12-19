# Routing balance in a closed queueing network

Let $N\ge 1$ and let $P=(p_{ij})_{i,j=1}^N$ be the routing matrix of a closed network, a [stochastic matrix](../../markov-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md): after service at station $i$, a customer goes to station $j$ with probability $p_{ij}$. A real row vector $\Lambda=(\Lambda_1,\ldots,\Lambda_N)$ of relative traffic rates solves the closed traffic equations if

$$
\Lambda_i=\sum_{j=1}^N\Lambda_jp_{ji},\qquad i=1,\ldots,N.
$$

Then:

1. $\Lambda$ solves the closed traffic equations if and only if $\Lambda P=\Lambda$;
2. if $\Lambda$ is a strictly positive solution, then $\Lambda/\sum_j\Lambda_j$ is a [stationary](../../markov-chains/kolmogorov-s-criterion-for-reversibility/is-stationary.md) [probability distribution](../../markov-chains/kolmogorov-s-criterion-for-reversibility/distribution.md) of $P$;
3. if $P$ is [irreducible](../../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md), there is a strictly positive solution, and any two strictly positive solutions $\Lambda$, $\Lambda'$ satisfy $\Lambda'=c\Lambda$ for some $c>0$.

No aperiodicity is assumed.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, lecture notes, Eindhoven University of Technology, January 5, 2017, [§7.2 and §7.6, equation (7.12) and Remark 7.9](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf) (pp. 52 and 59), for Markov routing, the closed traffic equations and their scale convention.
- H. Daduna, *Stochastic Networks with Product Form Equilibrium*, *Handbook of Statistics* 19 (2001), [Definition 2.9 and Theorem 2.10, equation (4), pp. 315–316](https://doi.org/10.1016/S0169-7161(01)19013-9), for irreducible closed routing and the unique probability solution of the traffic equation.
- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., AMS (2017), [§1.5, Corollary 1.17 and its proof, and Proposition 1.19](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf) (p. 13), with Lemma 1.13 (p. 10), for the one-dimensional solution space and positivity for an irreducible finite chain without aperiodicity. The proof here obtains the stationary law by Abel means and its positivity from $\pi=\pi P^n$.
