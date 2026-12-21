# Spitzer's combinatorial identity for random-walk maxima

For any i.i.d. real random walk, the generating function of the Laplace transform of the running maximum $M_n = \max_{0 \le k \le n} S_k$ equals the exponential of a harmonic series of positive-part Laplace transforms $\mathbb{E}[e^{-\lambda S_n^+}]$.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with partial sums $S_0 = 0$, $S_n = \sum_{j=1}^n X_j$, running maximum $M_n = \max_{0 \le k \le n} S_k$, and positive part $S_n^+ = \max(S_n, 0)$. Let $(\tau_1^+, H_1^+)$ be the first strict ascending ladder epoch and height. Then for every complex $s$ with $|s| < 1$ and every $\lambda \in \mathbb{C}$ with $\operatorname{Re}(\lambda) \ge 0$, the following two identities hold.

**Spitzer's identity.**

$$
\sum_{n=0}^{\infty} s^n \,\mathbb{E}\bigl[e^{-\lambda M_n}\bigr] = \exp\!\left(\sum_{n=1}^{\infty} \frac{s^n}{n}\,\mathbb{E}\bigl[e^{-\lambda S_n^+}\bigr]\right).
$$

**Spitzer–Baxter bivariate ladder identity.**

$$
1 - \mathbb{E}\bigl[s^{\tau_1^+} e^{-\lambda H_1^+} \mathbf{1}_{\{\tau_1^+ < \infty\}}\bigr] = \exp\!\left(-\sum_{n=1}^{\infty} \frac{s^n}{n}\,\mathbb{E}\bigl[e^{-\lambda S_n} \mathbf{1}_{\{S_n > 0\}}\bigr]\right).
$$

Both series inside the exponentials converge absolutely for $|s| < 1$ because $|e^{-\lambda S_n^+}| \le 1$ and $|e^{-\lambda S_n}\mathbf{1}_{\{S_n > 0\}}| \le 1$ whenever $\operatorname{Re}(\lambda) \ge 0$.

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](ladder-epochs-and-ladder-heights.md)
- [Finite-horizon reflected walk maximum law](../../ident-distrib-endpoint-prefix-max.md)

## Proof depends on

- [Ladder epochs, ladder heights, and first-passage survival time](ladder-epochs-and-ladder-heights.md)
- [Cyclic lemma for real partial sums](cyclic-lemma-for-real-partial-sums.md)
- [Finite-horizon reflected walk maximum law](../../ident-distrib-endpoint-prefix-max.md)
- [Strong Markov property for i.i.d. sequences: the post-stopping-time sequence is i.i.d](../../../strong-markov-property-of-i-i-d-sequences/strong-markov-iid-post-stopping-time-seq.md)

## Sources

- F. Spitzer, *A combinatorial lemma and its application to probability theory*, Trans. Amer. Math. Soc. 82 (1956), 323–339, Theorem 3.1, [AMS](https://doi.org/10.1090/S0002-9947-1956-0079851-X).
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XVIII, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
