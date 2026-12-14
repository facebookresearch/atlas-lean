# Cyclic lemma for real partial sums

Among the $n$ cyclic permutations of any finite sequence of $n \ge 1$ real numbers with positive sum, at least one has $n$ as a [strict ascending ladder index](../is-strict-ladder-index.md), and every such shift has the same number of strict ascending ladder indices as there are such shifts.

Let $n \ge 1$ and let $(x_1, \dots, x_n) \in \mathbb{R}^n$ be a finite sequence of real numbers with positive total sum $s_n = \sum_{j=1}^n x_j > 0$. For each $j \in \{0, 1, \dots, n - 1\}$, let $(x_1^{(j)}, \dots, x_n^{(j)})$ denote the $j$-th cyclic shift

$$
x_m^{(j)} = x_{((j + m - 1) \bmod n) + 1} \qquad (1 \le m \le n),
$$

with [partial sums](../shift-partial-sum.md) $s_0^{(j)} = 0$ and $s_k^{(j)} = \sum_{m=1}^k x_m^{(j)}$ for $1 \le k \le n$.

**Existence of a strictly positive cyclic shift.** There is a last index $j^* \in \{0, \dots, n - 1\}$ at which $s_0^{(0)}, \dots, s_{n-1}^{(0)}$ attain their minimum ($s_{j^*}^{(0)} \le s_k^{(0)}$ for every $k < n$, and $s_{j^*}^{(0)} < s_k^{(0)}$ for $j^* < k < n$), and for every such $j^*$ the cyclic shift by $j^*$ satisfies $s_k^{(j^*)} > 0$ for every $k \in \{1, \dots, n\}$.

**Feller's cyclic ladder lemma.** Call a cyclic shift $j \in \{0, \dots, n - 1\}$ *terminal-maximal* if $n$ is a strict ascending ladder index for that shift, meaning $s_n^{(j)} > s_k^{(j)}$ for every $k \in \{0, 1, \dots, n - 1\}$. Let $r$ be the number of terminal-maximal cyclic shifts of $(x_1, \dots, x_n)$. Then $r \ge 1$, and every terminal-maximal cyclic shift has exactly $r$ strict ascending ladder indices in $\{1, \dots, n\}$.

**Exchangeable consequence.** Let $X_1, X_2, \dots$ be measurable real functions on a measurable space, with $(X_1, \dots, X_n)$ [exchangeable](../is-exchangeable.md) under a measure $\mathbb{P}$, and [partial sums](../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md) $S_k$. Then

$$
\mathbb{P}(S_1 > 0, \dots, S_n > 0) \ge \frac{1}{n}\,\mathbb{P}(S_n > 0),
$$

and, writing $\tau_r^+ = n$ for the event that $n$ is the $r$-th [strict ascending ladder epoch](../is-strict-ladder-epoch.md) ($1 \le r \le n$),

$$
\sum_{r=1}^{n} \frac{1}{r}\,\mathbb{P}(\tau_r^+ = n) = \frac{1}{n}\,\mathbb{P}(S_n > 0).
$$

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, combinatorial lemma, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
- F. Spitzer, *A combinatorial lemma and its application to probability theory*, Trans. Amer. Math. Soc. 82 (1956), 323–339, [AMS](https://doi.org/10.1090/S0002-9947-1956-0079851-X).
- L. Takács, *Theory of Random Fluctuations*, manuscript (1973; EURANDOM release, 2016), Chapter II, §19: Theorem 1 (pp. II-23–II-24) for the cyclic ladder lemma, and equation (8) (p. II-26) for the identity of the exchangeable consequence, stated there for independent and identically distributed random variables. Derived here: the existence of a strictly positive shift, the identity for exchangeable random variables, and the inequality.
