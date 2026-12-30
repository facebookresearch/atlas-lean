# Entry-moment comparison of smoothed Wigner log-characteristic maxima

Let $(H_N)_{N\ge2}$ and $(M_N)_{N\ge2}$ be real symmetric Wigner matrix families with uniform subexponential entry tails. Fix $K_1,K_2\ge0$ independently of $N$, and put $\varphi_N=\exp(C_0(\log\log N)^2)$, with $C_0>0$ as in (2.6) of Bourgade–Lopatto–Zeitouni. Assume that for every $N\ge2$ and every $1\le a\le b\le N$,

$$
\mathbb E(H_N)_{ab}^{\,k}=\mathbb E(M_N)_{ab}^{\,k}\quad(1\le k\le3),\qquad
\left|\mathbb E(H_N)_{ab}^{\,4}-\mathbb E(M_N)_{ab}^{\,4}\right|\le K_1 N^{-2}\varphi_N^{-K_2}.
$$

Fix $0<r<2$ and $C_*>0$. For each $N$, take any $x\in[N^{-1},1]$ and any nonempty deterministic set $J\subset\{E+ix:E\in\mathbb R,\ |E|<2-r\}$ with $|J|\le C_*N$. Write $F_N(X)$ for the [smoothed maximum](wigner-log-characteristic-soft-maximum.md) of the centered, resolvent-regularized log-characteristic values of $X$ on $J$. Let $S:\mathbb R\to\mathbb R$ be smooth with $\sup_{u\in\mathbb R}|S^{(j)}(u)|\le K_1$ for $0\le j\le5$, where $S^{(0)}=S$.

There exists $C>0$, depending only on $K_1$, $r$, $C_*$ and the fixed Wigner class constants, such that if $K_2>C$, then for all sufficiently large $N$ (with the threshold allowed to depend on $K_2$), uniformly in $x$, $J$ and $S$ as above,

$$
\left|\mathbb E S(F_N(H_N))-\mathbb E S(F_N(M_N))\right|\le C\varphi_N^{-K_2/2}.
$$

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Smoothed maximum of centered log-characteristic values](wigner-log-characteristic-soft-maximum.md)

## Proof depends on

- [Single-entry derivatives of the smoothed log-characteristic maximum](wigner-soft-maximum-entry-derivatives.md)

## Proof sketch

Take independent copies of the two matrices, which does not change either marginal expectation. Enumerate the $q=N(N+1)/2$ upper-triangular positions and let $X^{(\ell)}$ use the first $\ell$ entries from $H_N$ and the rest from $M_N$, with the lower triangle filled by symmetry. Thus $X^{(0)}=M_N$ and $X^{(q)}=H_N$, and each hybrid belongs to the same uniform Wigner class. In the replacement at position $(a,b)$, let $B$ be the common matrix with that entry zeroed, and let $V$ have ones at $(a,b)$ and $(b,a)$, counted only once on the diagonal, and zeros elsewhere. Put $t_B(s)=S(F_N(B+sV))$. Taylor-expand at $s=0$ through order four for $s=(H_N)_{ab}$ and $s=(M_N)_{ab}$.

The base matrix $B$ is independent of both replacement entries. The constant term cancels, and the first three terms cancel in expectation by moment matching. The fourth term is $\mathbb E[t_B^{(4)}(0)]/4!$ times the fourth-moment difference. The chain rule and the soft-maximum derivative bounds, using the deterministic polynomial bounds on the exceptional event, give $|\mathbb E[t_B^{(4)}(0)]|\le C\varphi_N^{50}$ as in (5.28).

For a replacement entry $\xi$, the fifth-order remainder is bounded by $|\xi|^5\sup_{0\le w\le1}|t_B^{(5)}(w\xi)|/5!$. On the good event the supremum is at most $C\varphi_N^{60}$, and $\mathbb E|\xi|^5\le C N^{-5/2}$. On the exceptional event of probability $O(N^{-D})$, use the deterministic polynomial derivative bound and Cauchy–Schwarz with $\mathbb E|\xi|^{10}\le C N^{-5}$, taking $D$ sufficiently large. This does not require independence of the remainder derivative and $\xi$. Summing the two contributions over all $q$ replacements gives a bound of order $\varphi_N^{50-K_2}+N^{-1/2}\varphi_N^{60}$. Both terms are $O(\varphi_N^{-K_2/2})$ when $K_2$ is fixed and sufficiently large, since every fixed power of $\varphi_N$ is $N^{o(1)}$.

## Remarks

- The matching condition is positionwise, as used in (5.21)–(5.27). No identical-distribution assumption on the upper-triangular entries is needed for the cancellation.
- This is a comparison at positive height, down to $1/N$. Lemmas 5.1–5.2 relate the smoothed statistic to the normalized grid maximum at that height; they do not replace it by a real-axis supremum. The [leading bulk maximum theorem](wigner-leading-log-characteristic-maximum.md) uses a separate argument to remove the height and grid restrictions.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal Rigidity and Maximum of the Characteristic Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §2, (2.6), and §5.1, Theorem 5.7, especially (5.21)–(5.30).
