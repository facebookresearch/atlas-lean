# Entry-moment comparison of smoothed Wigner log-characteristic maxima

Let $H_N$ and $M_N$ be [real symmetric Wigner matrices](subexponential-wigner-matrix-family.md) in the subexponential class, in dimensions $N\ge 2$. Write $\varphi_N=\exp(C_0(\log\log N)^2)$ as in (2.6) of Bourgade–Lopatto–Zeitouni. Assume the first three entry moments agree and the absolute difference of fourth moments is at most $K_1 N^{-2}\varphi_N^{-K_2}$, entry by entry in the upper triangle. Here $K_1,K_2\ge 0$ are fixed.

For a matrix $X$ let $m_X(w)=N^{-1}\sum_{j=1}^N(\lambda_j(X)-w)^{-1}$. Fix $0<r<2$, a height $x\in[N^{-1},1]$, and a nonempty deterministic set $J$ of at most $C_*N$ points $z=E+ix$ with $|E|<2-r$, for fixed $C_*>0$. The regularization in §5.1 is

$$
\widetilde\alpha_z(X)=N\log|-E-iN^{100}|-\operatorname{Im}\int_x^{N^{100}}N m_X(E+i\eta)\,d\eta
-N\int_{\mathbb R}\log|z-y|\,\rho_{\mathrm{sc}}(y)\,dy.
$$

Set $F_N(X)=(\log N)^{-2}\log\sum_{z\in J}\exp((\log N)\widetilde\alpha_z(X))$. If $S:\mathbb R\to\mathbb R$ is smooth and $\|S^{(j)}\|_\infty\le K_1$ for $0\le j\le 5$, then, for a constant $C=C(K_1)$ in the fixed bulk and tail setting and for $K_2>C$, uniformly in the stated heights,

$$
\bigl|\mathbb E S(F_N(H_N))-\mathbb E S(F_N(M_N))\bigr|\le C\varphi_N^{-K_2/2}.
$$

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Semicircle density](../../semicircle-pdfreal.md)
- [Stieltjes transform and inversion](../../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Resolvent, Schur complement and Ward identity](../../local-laws-and-rigidity/resolvent-schur-complement-and-ward-identity.md)

## Expansion

State the single-entry resolvent derivative bounds and regularization estimates of Lemmas 5.1 and 5.4–5.6. Use the local-law and rigidity estimates of Theorem 2.2, (2.7)–(2.9), for the stated Wigner class, including heights down to $1/N$ in the comparison. Record the moment cancellation and the control of the fifth-order remainder for the replacements in (5.21)–(5.22).

## Remarks

The [Tao–Vu four-moment theorem](../../dyson-bm-bulk-and-edge-universality/tao-vu-four-moment-theorem.md) concerns a different observable, a fixed number of individual eigenvalues, rather than this smoothed log-determinant maximum.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §5.1, (5.1)–(5.9) and Theorem 5.7, pp. 200–205. The proof uses matching at the current upper-triangular position $(i,j)$ in (5.21)–(5.22). See §6, (6.4) and (6.8), for the maximum comparisons after undoing the regularization.
