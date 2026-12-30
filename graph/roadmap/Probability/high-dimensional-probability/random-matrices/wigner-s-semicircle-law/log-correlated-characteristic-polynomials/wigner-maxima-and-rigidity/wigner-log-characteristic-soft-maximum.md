# Smoothed maximum of centered log-characteristic values

Let $N\ge2$ be an integer and $X$ a real symmetric $N\times N$ matrix with eigenvalues $\lambda_1(X),\ldots,\lambda_N(X)$ counted with multiplicity. Write $m_X(w)=N^{-1}\sum_{j=1}^N(\lambda_j(X)-w)^{-1}$ for the Stieltjes transform at $w$ in the upper half-plane, and let $\rho_{\mathrm{sc}}(y)=(2\pi)^{-1}\sqrt{\max(4-y^2,0)}$. Fix $0<r<2$, $x\in[N^{-1},1]$, and a nonempty finite set $J\subset\{E+ix:E\in\mathbb R,\ |E|<2-r\}$. For $z=E+ix$ in $J$, set

$$
\widetilde\alpha_z(X)=N\log|-E-iN^{100}|-\operatorname{Im}\int_x^{N^{100}} N m_X(E+i\eta)\,d\eta-N\int_{\mathbb R}\log|z-y|\,\rho_{\mathrm{sc}}(y)\,dy.
$$

The smoothed maximum is the real-valued function

$$
F_N(X)=\frac{1}{\delta}\log\sum_{z\in J}\exp(\delta\nu\widetilde\alpha_z(X)),\qquad \delta=(\log N)^2,\quad \nu=\frac{1}{\log N}.
$$

All logarithms are natural. The positive lower height keeps the resolvents and centering integral nonsingular, and the sum inside the logarithm is positive. For fixed $N,x,J$, this defines a smooth function of the real symmetric matrix entries.

## Depends on

- [Semicircle density](../../semicircle-pdfreal.md)
- [Stieltjes transform and inversion](../../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Remarks

Write $\alpha_z(X)=\sum_{j=1}^N\log|z-\lambda_j(X)|-N\int_{\mathbb R}\log|z-y|\rho_{\mathrm{sc}}(y)\,dy$ for the centered log-characteristic value without the cutoff replacement. By (5.4)–(5.5), $\alpha_z-\widetilde\alpha_z$ is exactly the difference between $\sum_{j=1}^N\log|\lambda_j(X)-E-iN^{100}|$ and $N\log|-E-iN^{100}|$. For a [Wigner matrix](subexponential-wigner-matrix-family.md), rigidity (2.9) bounds the eigenvalues in a fixed compact interval except on an event of probability at most $C_D N^{-D}$ for any fixed $D>0$. On that event's complement the fundamental theorem of calculus bounds the cutoff difference by $C N^{-10}$ simultaneously for all $|E|<2-r$ and all allowed $x$, as in Lemma 5.1.

Factoring out the largest exponential, as in Lemma 5.2, gives the deterministic estimate

$$
0\le F_N(X)-\frac{\max_{z\in J}\widetilde\alpha_z(X)}{\log N}\le\frac{\log|J|}{(\log N)^2}.
$$

Consequently, for a Wigner matrix and $|J|\le C_*N$ with $C_*>0$ fixed, the difference between $F_N(X)$ and $\max_{z\in J}\alpha_z(X)/\log N$ is at most $\log|J|/(\log N)^2+C N^{-10}/\log N$ outside the same exceptional event.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal Rigidity and Maximum of the Characteristic Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §5.1, (5.1)–(5.9) and Lemmas 5.1–5.2; §2, Theorem 2.2, (2.9). The log-sum-exp formula uses (5.7) with the parameter choices preceding (5.9).
