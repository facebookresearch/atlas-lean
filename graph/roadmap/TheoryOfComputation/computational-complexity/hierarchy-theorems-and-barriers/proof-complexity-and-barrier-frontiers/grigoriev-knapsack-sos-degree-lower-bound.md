# Grigoriev's Sum-of-Squares degree lower bound for Boolean Knapsack

For any integer $n \ge 1$ and non-integer $r \in (0, n) \setminus \mathbb{Z}$, every Positivstellensatz (Sum-of-Squares) refutation of $\sum_{i=1}^n x_i = r$ over $\{0, 1\}^n$ has degree at least $\min(2\lfloor \min(r, n - r) \rfloor + 3, n)$.

## Statement

Let $n \ge 1$ be an integer and let $r \in (0, n) \setminus \mathbb{Z}$ be a non-integer real number. Consider the unsatisfiable Boolean Knapsack polynomial system over $\mathbb{R}[x_1, \dots, x_n]$:

$$
x_i^2 - x_i = 0 \quad (1 \le i \le n), \qquad \sum_{i=1}^{n} x_i - r = 0.
$$

Every Positivstellensatz (Sum-of-Squares) refutation

$$
-1 = \sum_j s_j(x)^2 + q(x)\Bigl(\sum_{i=1}^{n} x_i - r\Bigr) + \sum_{i=1}^{n} p_i(x)(x_i^2 - x_i)
$$

has total refutation degree

$$
d = \max\Bigl(\{\deg(s_j^2)\}_j \cup \{\deg(q) + 1\} \cup \{\deg(p_i) + 2\}_{i=1}^n\Bigr)
$$

satisfying

$$
d \ge \min\bigl(2 \lfloor \min(r, n - r) \rfloor + 3,\; n\bigr).
$$

In particular, whenever $0 < r \le n/2$, $r \notin \mathbb{Z}$, and $2 \lfloor r \rfloor + 3 \le n$, there is no Positivstellensatz refutation of degree at most $2 \lfloor r \rfloor + 2$ (and for $r = \Theta(n)$ bounded away from $0$ and $n$, the required Sum-of-Squares degree is $\Omega(n)$).

## Proof

By replacing $x_i$ with $1 - x_i$ if needed, assume $0 < r \le n/2$. Set $D = \min(2\lfloor r \rfloor + 2, n - 1)$ and $t = \lfloor D / 2 \rfloor$ (so $t = \min(\lfloor r \rfloor + 1, \lfloor (n - 1)/2 \rfloor)$). Define the permutation-symmetric linear pseudo-expectation $\tilde{\mathbb{E}}$ on *all* multilinear polynomials in $x_1, \dots, x_n$ (of every degree $0 \le m \le n$) by setting $\tilde{\mathbb{E}}[1] = 1$ and

$$
\tilde{\mathbb{E}}\Bigl[\prod_{i \in S} x_i\Bigr] = \mu_m = \frac{r(r - 1)\cdots(r - m + 1)}{n(n - 1)\cdots(n - m + 1)} \qquad (|S| = m \le n).
$$

For every $0 \le m < n$, the falling-factorial identity $m \mu_m + (n - m) \mu_{m+1} - r \mu_m = 0$ implies $\tilde{\mathbb{E}}[q(x)(\sum_i x_i - r)] = 0$ whenever $\deg(q) \le n - 1$, and reducing modulo $x_i^2 - x_i$ makes $\tilde{\mathbb{E}}$ vanish on every ideal term of total degree at most $n$. Any refutation of total degree at most $D \le n - 1$ satisfies $\deg(q) \le D - 1 < n$ and $\deg(s_j) \le \lfloor D / 2 \rfloor = t$. Grigoriev diagonalizes the degree-$t$ moment matrix in the Johnson association scheme and proves all eigenvalues are nonnegative for $t \le \lfloor r \rfloor + 1$, giving $\tilde{\mathbb{E}}[s_j^2] \ge 0$ and ruling out every refutation of total degree at most $D$, hence $d \ge D + 1 = \min(2\lfloor r \rfloor + 3, n)$.

## Depends on

- [Sums-of-Squares proof system](../../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [Size-degree trade-off for Sums-of-Squares and Positivstellensatz proofs](../../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/semialgebraic-proof-systems/positivstellensatz-size-degree-tradeoff.md)

## Proof depends on

- [Sums-of-Squares proof system](../../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/sums-of-squares-proof-system.md)
- [Size-degree trade-off for Sums-of-Squares and Positivstellensatz proofs](../../../../Logic/proof-theory/proof-complexity/algebraic-and-semialgebraic-proof-systems/semialgebraic-proof-systems/positivstellensatz-size-degree-tradeoff.md)

## Sources

- D. Grigoriev, "Complexity of Positivstellensatz proofs for the knapsack", *Computational Complexity* 10(2):139–154, 2001, Theorem 1, [https://doi.org/10.1007/s00037-001-8192-0](https://doi.org/10.1007/s00037-001-8192-0).
