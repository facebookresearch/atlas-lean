# Discrete arcsine laws for continuous symmetric random walks

For any continuous symmetric i.i.d. random walk of length $n$, both the time of the maximum and the number of positive partial sums follow the exact universal discrete arcsine law $q_k q_{n-k} = \binom{2k}{k}\binom{2n-2k}{n-k} 4^{-n}$.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with a continuous symmetric distribution, and set $S_0 = 0$ and $S_k = \sum_{j=1}^k X_j$ for $1 \le k \le n$. Because $S_0, S_1, \dots, S_n$ are almost surely pairwise distinct, the maximizer $T_n^{\max} = \arg\max_{0 \le k \le n} S_k$ is almost surely unique. Define also the positive occupation count $N_n^+ = \sum_{k=1}^n \mathbf{1}_{\{S_k > 0\}}$. Then for every $n \ge 1$ and every $k \in \{0, 1, \dots, n\}$,

$$
\mathbb{P}(T_n^{\max} = k) = \mathbb{P}(N_n^+ = k) = q_k q_{n-k} = \binom{2k}{k}\binom{2n - 2k}{n - k} 4^{-n},
$$

where $q_j = \binom{2j}{j} 4^{-j}$ is the universal Sparre Andersen survival probability.

As $n \to \infty$, both $T_n^{\max} / n$ and $N_n^+ / n$ converge in distribution to the arcsine law on $[0, 1]$, regardless of whether $\mathbb{E}[|X_1|]$ or $\operatorname{Var}(X_1)$ is finite.

## Depends on

- [Sparre Andersen universal survival theorem](sparre-andersen-universal-survival-theorem.md)

## Proof depends on

- [Sparre Andersen universal survival theorem](sparre-andersen-universal-survival-theorem.md)
- [Cyclic lemma for real partial sums](cyclic-lemma-for-real-partial-sums.md)

## Sources

- E. Sparre Andersen, *On the fluctuations of sums of random variables*, Math. Scand. 1 (1953), 263–285, [Math. Scand.](https://doi.org/10.7146/math.scand.a-10385).
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
