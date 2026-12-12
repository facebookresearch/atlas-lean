# Sparre Andersen generating-function identity for survival probabilities

For any i.i.d. real random walk, the generating function of the survival probabilities $q_n = \mathbb{P}(S_1 > 0, \dots, S_n > 0)$ is determined solely by the one-dimensional positivity probabilities $\mathbb{P}(S_n > 0)$.

Let $(X_j)_{j \ge 1}$ be i.i.d. real-valued random variables with partial sums $S_n = \sum_{j=1}^n X_j$ ($S_0 = 0$), first-passage time $\tau = \inf\{n \ge 1 : S_n \le 0\}$, and survival probabilities $q_0 = 1$ and $q_n = \mathbb{P}(\tau > n) = \mathbb{P}(S_1 > 0, \dots, S_n > 0)$ for $n \ge 1$. Let $q_0^{\ge} = 1$ and $q_n^{\ge} = \mathbb{P}(S_1 \ge 0, \dots, S_n \ge 0)$ ($n \ge 1$) be the corresponding weak survival probabilities. Then for every complex $s$ with $|s| < 1$,

$$
\sum_{n=0}^{\infty} q_n s^n = \exp\!\left(\sum_{n=1}^{\infty} \frac{s^n}{n}\,\mathbb{P}(S_n > 0)\right), \qquad \sum_{n=0}^{\infty} q_n^{\ge} s^n = \exp\!\left(\sum_{n=1}^{\infty} \frac{s^n}{n}\,\mathbb{P}(S_n \ge 0)\right).
$$

Equivalently, writing $f_n = \mathbb{P}(\tau = n) = q_{n-1} - q_n$ ($n \ge 1$), the first-passage generating function satisfies, for every $|s| < 1$,

$$
1 - \sum_{n=1}^{\infty} f_n s^n = (1 - s) \sum_{n=0}^{\infty} q_n s^n = \exp\!\left(-\sum_{n=1}^{\infty} \frac{s^n}{n}\,\mathbb{P}(S_n \le 0)\right).
$$

## Depends on

- [Ladder epochs, ladder heights, and first-passage survival time](ladder-epochs-and-ladder-heights.md)

## Proof depends on

- [Ladder epochs, ladder heights, and first-passage survival time](ladder-epochs-and-ladder-heights.md)
- [Spitzer's combinatorial identity for random-walk maxima](spitzer-baxter-combinatorial-identity.md)

## Sources

- E. Sparre Andersen, *On the fluctuations of sums of random variables*, Math. Scand. 1 (1953), 263–285, [Math. Scand.](https://doi.org/10.7146/math.scand.a-10385).
- E. Sparre Andersen, *On the fluctuations of sums of random variables II*, Math. Scand. 2 (1954), 195–223, [Math. Scand.](https://doi.org/10.7146/math.scand.a-10407).
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
