# Cyclic lemma for real partial sums

Among the $n$ cyclic permutations of any finite sequence of $n \ge 1$ real numbers with positive sum, at least one has $n$ as a strict ascending ladder index, and every such shift has the same number of strict ascending ladder indices as there are such shifts.

Let $n \ge 1$ and let $(x_1, \dots, x_n) \in \mathbb{R}^n$ be a finite sequence of real numbers with positive total sum $s_n = \sum_{j=1}^n x_j > 0$. For each $j \in \{0, 1, \dots, n - 1\}$, let $(x_1^{(j)}, \dots, x_n^{(j)})$ denote the $j$-th cyclic shift

$$
x_m^{(j)} = x_{((j + m - 1) \bmod n) + 1} \qquad (1 \le m \le n),
$$

with partial sums $s_0^{(j)} = 0$ and $s_k^{(j)} = \sum_{m=1}^k x_m^{(j)}$ for $1 \le k \le n$.

**Existence of a strictly positive cyclic shift.** Let $m = \min_{0 \le k < n} s_k^{(0)}$ and let $j^* = \max\{k \in \{0, \dots, n - 1\} : s_k^{(0)} = m\}$ be the last index attaining the minimum. Then the cyclic shift by $j^*$ satisfies $s_k^{(j^*)} > 0$ for every $k \in \{1, \dots, n\}$.

**Feller's cyclic ladder lemma.** Call a cyclic shift $j \in \{0, \dots, n - 1\}$ *terminal-maximal* if $n$ is a strict ascending ladder index for that shift, meaning $s_n^{(j)} > s_k^{(j)}$ for every $k \in \{0, 1, \dots, n - 1\}$. Let $r$ be the number of terminal-maximal cyclic shifts of $(x_1, \dots, x_n)$. Then $r \ge 1$, and every terminal-maximal cyclic shift has exactly $r$ strict ascending ladder indices in $\{1, \dots, n\}$.

**Exchangeable probability consequence.** For exchangeable real random variables $(X_1, \dots, X_n)$ with $\mathbb{P}(S_n > 0) > 0$, averaging over cyclic shifts yields

$$
\mathbb{P}(S_1 > 0, \dots, S_n > 0) \ge \frac{1}{n}\,\mathbb{P}(S_n > 0),
$$

and, more precisely, writing $\tau_r^+$ for the $r$-th strict ascending ladder epoch ($1 \le r \le n$),

$$
\sum_{r=1}^{n} \frac{1}{r}\,\mathbb{P}(\tau_r^+ = n) = \frac{1}{n}\,\mathbb{P}(S_n > 0).
$$

## Depends on

- [Partial sums of a random walk](../../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)

## Proof depends on

- [Partial sums of a random walk](../../../drift-and-oscillation-of-random-walks/random-walk-partial-sum.md)

## Sources

- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed., Wiley (1971), Chapter XII, combinatorial lemma, [Wiley](https://www.wiley.com/en-us/An+Introduction+to+Probability+Theory+and+Its+Applications%2C+Volume+2%2C+2nd+Edition-p-9780471257097).
- F. Spitzer, *A combinatorial lemma and its application to probability theory*, Trans. Amer. Math. Soc. 82 (1956), 323–339, [AMS](https://doi.org/10.1090/S0002-9947-1956-0079851-X).
