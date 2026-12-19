# Empirical mean of a Markov chain after burn-in

Let $P$ be a Markov kernel on a Polish metric space $E$ with Borel sets, and let $(X_k)_{k\ge0}$ be a discrete-time Markov chain with transition kernel $P$. For a Lipschitz function $f:E\to\mathbb R$, integer burn-in $T_0\ge0$ and sample count $T\ge1$, the **empirical mean after burn-in** is

$$
\widehat\pi(f)=\frac1T\sum_{k=T_0+1}^{T_0+T} f(X_k).
$$

In particular, with no burn-in the first included state is $X_1$, not $X_0$. Write $\mathbb P_x$ and $\mathbb E_x$ for the chain law and expectation with the deterministic initial state $X_0=x$.

## Depends on

- [Canonical Markov chain measure](../../../construction-of-markov-chains/markov-chain-measure.md)
- [Expectation under the chain started from a point](../../../construction-of-markov-chains/markov-expectation.md)
- [Sum over a finite set](../../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

None.

## Sources

- A. Joulin and Y. Ollivier, *Curvature, concentration and error estimates for Markov chain Monte Carlo*, Ann. Probab. 38 (2010), 2418–2442 ([DOI:10.1214/10-AOP541](https://doi.org/10.1214/10-AOP541)); [electronic reprint, arXiv:0904.1312v2](https://arxiv.org/pdf/0904.1312v2), §1.1, p. 3, for the chain law and expectation; §1.2, p. 5, for the estimator and its indexing.
