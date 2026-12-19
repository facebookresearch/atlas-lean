# FSZ shifted Hurwitz-zeta linear forms

Fischler, Sprang and Zudilin sum a well-poised rational function with step $1/D$ over the shifted points $m + j/D$. This page asks how each of these shifted series can be written using values of the Hurwitz zeta function at the shift $j/D$.

Let $s$ and $D$ be positive integers with $s$ odd and $s \ge 3D$, and let $n \ge 1$ be an integer such that $Dn$ is even. Define the rational function

$$
R_n(t) = D^{3Dn}\, n!^{s + 1 - 3D}\, \frac{\prod_{j=0}^{3Dn} \bigl(t - n + \frac{j}{D}\bigr)}{\prod_{j=0}^{n} (t + j)^{s+1}}
$$

and, for each $j \in \{1, \dots, D\}$, the shifted series $r_{n,j} = \sum_{m=1}^{\infty} R_n\bigl(m + \frac{j}{D}\bigr)$. For $i \ge 2$ and $\alpha > 0$, let $\zeta(i, \alpha) = \sum_{m=0}^{\infty} (m + \alpha)^{-i}$ be the Hurwitz zeta function.

**Lemma.** Then there exist rational numbers $\rho_i$ (independent of $j$, for odd $i$ with $3 \le i \le s$) and $\rho_{0,j}$ ($1 \le j \le D$) such that

$$
r_{n,j} = \rho_{0,j} + \sum_{\substack{3 \le i \le s \\ i\ \text{odd}}} \rho_i\, \zeta\left(i, \frac{j}{D}\right).
$$

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof route

Expand $R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} / (t + k)^i$. For each $k \in \{0, \dots, n\}$, the numerator factor at $j = D(n + k)$ equals $t + k$, so it cancels one power of the pole at $t = -k$ and lowers its order from $s + 1$ to $s$. Moreover $R_n(t) = O(t^{-2})$, since $s \ge 3D$ implies $(s+1)(n+1) - (3Dn + 1) \ge n + s \ge 2$. Sum against $z^m$ ($0 < z < 1$) to write the partial sums with the Lerch transcendent $\Phi(z, i, j/D)$, then let $z \to 1^-$, using $\sum_{k=0}^n a_{1,k} = 0$. Because $s$ is odd and $Dn$ is even, $R_n(-n - t) = -R_n(t)$. This forces $a_{i, n-k} = (-1)^{i+1} a_{i,k}$, so $\rho_i = \sum_{k=0}^n a_{i,k} = 0$ for every even $i$.

## Sources

- S. Fischler, J. Sprang, and W. Zudilin, [*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X), *Compositio Mathematica* 155 (2019), no. 5, pp. 938–952 ([arXiv:1803.08905v2](https://arxiv.org/abs/1803.08905v2)), Lemma 2.1.
