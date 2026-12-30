# Single-entry derivatives of the smoothed log-characteristic maximum

Let $H_N$ be a real symmetric Wigner matrix family with uniform subexponential entry tails, and put $\varphi_N=\exp(C_0(\log\log N)^2)$ with $C_0>0$ as in (2.6). Fix $D>0$, $0<r<2$ and $C_*>0$. For $N\ge2$, take any $x\in[N^{-1},1]$ and nonempty deterministic $J\subset\{E+ix:E\in\mathbb R,\ |E|<2-r\}$ with $|J|\le C_*N$. Let $F_N$ be the smoothed maximum on $J$. Write $\partial_{ab}^k f(X)$ for the $k$-th derivative at zero of $t\mapsto f(X+tV_{ab})$, where $V_{ab}$ is the symmetric coordinate matrix, and let $\Theta_w^{(c,d)}$ scale entry $(c,d)$ and its transpose by $w$.

There is $C>0$, depending only on $D,r,C_*$ and the fixed Wigner class constants, such that outside an event of probability at most $CN^{-D}$,

$$
|\partial_{ab}^k F_N(\Theta_w^{(c,d)}H_N)|\le C\varphi_N^{12k}
$$

simultaneously for $1\le k\le5$, $1\le a\le b\le N$, $1\le c\le d\le N$, and $0\le w\le1$. The bound is uniform in the allowed $x,J$. For any real symmetric matrix in place of $H_N$, without any probability restriction, the same derivatives are bounded by $CN^C$.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Smoothed maximum of centered log-characteristic values](wigner-log-characteristic-soft-maximum.md)
- [Diagonal resolvent bounds under one-entry scaling](wigner-one-entry-resolvent-bound.md), for the symmetric coordinate and scaling conventions

## Proof depends on

- [Single-entry derivatives of regularized log-characteristic values](wigner-regularized-log-entry-derivatives.md)

## Proof sketch

For $u\in\mathbb R^J$ and $\delta,\nu>0$, put $L_{\delta,\nu}(u)=\delta^{-1}\log\sum_{z\in J}\exp(\delta\nu u_z)$. For every integer $d\ge1$ the sum of the absolute values of all its order-$d$ partial derivatives in $u$ is bounded by $C_d\delta^{d-1}\nu^d$, where $C_d$ depends only on $d$. This is (5.19) with the scaling by $\nu$ included: differentiation gives products of the normalized exponential weights and indicators of equal indices, whose sums are bounded independently of $|J|$ because the weights sum to one.

Apply the regularized-value derivative estimate simultaneously over $J$, increasing the failure exponent before the union bound. In the chain rule for the order-$k$ entry derivative, a term with $d$ derivatives of $L_{\delta,\nu}$ contains $d$ derivatives of regularized values whose orders sum to $k$. Their product is bounded by $C\varphi_N^{11k}$ on the good event. With $\delta=(\log N)^2$ and $\nu=(\log N)^{-1}$, the factor $\delta^{d-1}\nu^d$ is bounded by $C\varphi_N^k$ for $1\le d\le k\le5$. The same chain rule with the deterministic polynomial bounds proves the unconditional estimate.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal Rigidity and Maximum of the Characteristic Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §5.1, Lemma 5.6, (5.17)–(5.19), with the normalization from (5.7)–(5.9) and derivative inputs (5.11)–(5.12).
