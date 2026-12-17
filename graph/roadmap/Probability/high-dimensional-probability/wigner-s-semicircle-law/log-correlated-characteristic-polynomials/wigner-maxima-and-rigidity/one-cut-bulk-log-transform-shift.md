# Uniform bound on the one-cut log-transform shift

Let $A<B$ be real and $\beta>0$. For $s\in[A,B]$ set $\tau(s)=\sqrt{(s-A)(B-s)}$, and let $r$ be positive on $[A,B]$ with an analytic extension to $\mathbb C$. On $\mathbb C\setminus[A,B]$, let $b(u)$ be the analytic square root of $(u-A)(u-B)$ normalized by $b(u)/u\to1$ at infinity. For $\operatorname{Im} w>0$ define

$$
D(w)=\int_w^{w+i\infty}\left[\left(\frac14-\frac{1}{2\beta}\right)(b'(u)-1)+\frac1\pi\int_A^B\frac{r'(s)\tau(s)}{r(s)(s-u)}\,ds\right]\frac{du}{b(u)},
$$

where the outer integral follows the upward vertical ray. Let $p$ be a positive integer, let $\zeta,\xi\in\mathbb C^p$, and let $\boldsymbol z=(z_1,\ldots,z_p)\in\mathbb C^p$ with $\operatorname{Im}z_j>0$ for every $1\le j\le p$. Set

$$
\mu(\zeta,\xi,\boldsymbol z)=\sum_{j=1}^p\left[(\zeta_j-i\xi_j)D(z_j)+(\zeta_j+i\xi_j)\overline{D(z_j)}\right].
$$

Fix $M>0$ and $0<\kappa<(B-A)/2$. The absolute value of this shift is bounded by a constant depending only on $A,B,r,\beta,p,M,\kappa$, uniformly when $|\zeta_j|,|\xi_j|\le M$, $A+\kappa\le\operatorname{Re}z_j\le B-\kappa$, and $0<\operatorname{Im}z_j\le1$ for every $1\le j\le p$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices, Geom. Funct. Anal. 35 (2025), 161–253, doi:10.1007/s00039-025-00701-5; arXiv:2312.13335v2, equations (1.11), (B.7), and the shift estimate in Lemma B.2, proved using (B.9)–(B.10).
