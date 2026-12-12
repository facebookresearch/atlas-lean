# Fischler–Sprang–Zudilin shifted Hurwitz-zeta linear forms and denominators

Let $s$ and $D$ be positive integers with $s$ odd and $s \ge 3D$, and let $n \ge 1$ be an integer such that $Dn$ is even. Define the rational function

$$
R_n(t) = D^{3Dn}\, n!^{s + 1 - 3D}\, \frac{\prod_{j=0}^{3Dn} \bigl(t - n + \frac{j}{D}\bigr)}{\prod_{j=0}^{n} (t + j)^{s+1}}
$$

and, for each $j \in \{1, \dots, D\}$, the shifted series $r_{n,j} = \sum_{m=1}^{\infty} R_n\bigl(m + \frac{j}{D}\bigr)$. Then there exist rational numbers $\rho_i$ (independent of $j$, for odd $i$ with $3 \le i \le s$) and $\rho_{0,j}$ ($1 \le j \le D$) such that

$$
r_{n,j} = \rho_{0,j} + \sum_{\substack{3 \le i \le s \\ i\ \text{odd}}} \rho_i\, \zeta\left(i, \frac{j}{D}\right),
$$

where $\zeta(i, \alpha) = \sum_{m=0}^{\infty} (m + \alpha)^{-i}$ is the Hurwitz zeta function. Moreover, with $d_n = \operatorname{lcm}\{1, \dots, n\}$,

$$
d_n^{s + 1 - i} \rho_i \in \mathbb{Z} \quad (i = 3, 5, \dots, s)
\qquad\text{and}\qquad
d_{n+1}^{s + 1} \rho_{0,j} \in \mathbb{Z} \quad (j = 1, \dots, D).
$$

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof route

Expand $R_n(t) = \sum_{i=1}^{s} \sum_{k=0}^{n} a_{i,k} / (t + k)^i$ (for each $k \in \{0, \dots, n\}$, the numerator factor at $j = D(n + k)$ equals $t + k$, cancelling one power of the denominator pole at $t = -k$ and lowering its order from $s + 1$ to $s$; moreover $R_n(t) = O(t^{-2})$ since $s \ge 3D$ implies $(s+1)(n+1) - (3Dn + 1) \ge n + s \ge 2$), sum against $z^m$ ($0 < z < 1$) to express the partial sums via the Lerch transcendent $\Phi(z, i, j/D)$, and pass to $z \to 1^-$ using $\sum_{k=0}^n a_{1,k} = 0$. Since $s$ is odd and $Dn$ is even, $R_n(-n - t) = -R_n(t)$, forcing $a_{i, n-k} = (-1)^{i+1} a_{i,k}$ and hence $\rho_i = \sum_{k=0}^n a_{i,k} = 0$ for every even $i$. Factor $R_n(t) = (t - n) G(t)^{s+1-3D} \prod_{\ell=0}^{3D-1} F_{-n + \ell n/D}(t)$ into integer-residue simple-pole bricks to prove $d_n^{s+1-i} a_{i,k} \in \mathbb{Z}$. For $1 \le j \le D - 1$, the vanishing of $R_n(\ell_0 - k_0 + j/D)$ at every $0 \le \ell_0 \le k_0 \le n$ forces $v_p(k_0 - k_1) > v_p(d_{n+1})$ if any inner sum in $d_{n+1}^{s+1} \rho_{0,j}$ had negative $p$-adic valuation, a contradiction since $0 < |k_0 - k_1| \le n$.

## Sources

- S. Fischler, J. Sprang, and W. Zudilin, [*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X), *Compositio Mathematica* 155 (2019), no. 5, pp. 938–952 ([arXiv:1803.08905v2](https://arxiv.org/abs/1803.08905v2)), Lemmas 2.1 and 3.1.
