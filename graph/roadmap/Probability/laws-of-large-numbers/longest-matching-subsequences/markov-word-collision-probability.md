# Collision probabilities for two copies of a finite Markov chain

Let $P$ be the common transition matrix of two independent Markov chains $(X_j)$ and $(Y_j)$ on a nonempty finite state space $S$. Set $Q_{ij}=P_{ij}^2$ (entrywise square, not the matrix product $P^2$). Given $X_0=Y_0=i$ as the starting states, the probability of agreement at times $1,\ldots,n$ is $(Q^n\mathbf 1)_i$. If $P$ is irreducible and aperiodic, then the Perron root $p$ of $Q$ is positive and there are constants $0<c\le C<\infty$, uniform in $i$ and $n$, such that

$$c p^n\le \mathbb P_{i,i}(X_j=Y_j\text{ for }1\le j\le n)\le C p^n,$$

where $\mathbb P_{i,i}$ means the law of the independent chains both started at $i$. Thus for a window of $m\ge1$ letters with the first letters specified and equal, the probability that the remaining letters agree is comparable to $p^{m-1}$. A bound of the form $C' p^m$ for the whole window is uniform in both starting times and both initial laws.

## Depends on

- [Finite-state Markov chain with a given transition matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Irreducible stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)

## Proof depends on

- [Perron–Frobenius theorem for irreducible nonnegative matrices](../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius.md)
- [Powers of the entrywise squared transition matrix applied to the all-ones vector](squared-transition-pow-mul-vec-one-bound.md)

## Proof

From a matching state $i$, taking the next letter $j$ in both chains has probability $P_{ij}^2$. Summing the products of these entries over all common paths of $n$ transitions gives $(Q^n\mathbf 1)_i$. For an arbitrary pair of starting times, condition on the two first letters. Unequal first letters contribute zero; on equality the bound applies with $n=m-1$. The change from $p^{m-1}$ to $p^m$ only changes the constant.

The positive entries of $Q$ and $P$ occur at the same positions, so every positive path for $P$ is also a positive path for $Q$, and $Q$ is irreducible. Perron–Frobenius supplies $p>0$ and a strictly positive vector $v$ with $Qv=pv$. Applying the bound on powers of $Q$ against the all-ones vector gives the stated uniform constants. In the matching laws below $p$ is assumed strictly less than $1$.

## Sources

- R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Adv. Math. **55** (1985), 13–23, Theorem 3 and equation (9), p. 18. <https://doi.org/10.1016/0001-8708(85)90003-9> ([author-hosted copy](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-058.pdf)).
