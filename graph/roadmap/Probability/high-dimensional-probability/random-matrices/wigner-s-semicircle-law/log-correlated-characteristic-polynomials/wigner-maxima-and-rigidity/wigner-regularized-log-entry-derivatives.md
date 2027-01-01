# Single-entry derivatives of regularized log-characteristic values

Let $H_N$ be a real symmetric Wigner matrix family with uniform subexponential entry tails, and write $\varphi_N=\exp(C_0(\log\log N)^2)$ with $C_0>0$ as in (2.6). For $1\le a\le b\le N$, write $\partial_{ab}^k f(X)$ for the $k$-th derivative at $t=0$ of $t\mapsto f(X+tV_{ab})$, with the symmetric coordinate matrix $V_{ab}$ and the entry-scaling map $\Theta_w^{(c,d)}$ as in the one-entry resolvent bound. Fix $D>0$ and $0<r<2$. For each integer $N\ge2$ and each deterministic $z=E+ix$ with $|E|<2-r$ and $N^{-1}\le x\le1$, let $\widetilde\alpha_z$ be the resolvent-regularized centered value.

There is $C>0$, depending only on $D,r$ and the fixed Wigner class constants, such that outside an event of probability at most $CN^{-D}$,

$$
\left|\partial_{ab}^k\widetilde\alpha_z(\Theta_w^{(c,d)}H_N)\right|\le C\varphi_N^{11k}
$$

simultaneously for $1\le k\le5$, $1\le a\le b\le N$, $1\le c\le d\le N$, and $0\le w\le1$. The probability bound is uniform in the allowed $z$. For any real symmetric matrix in place of $H_N$, without any probability restriction, the same derivatives are bounded by $CN^C$.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Smoothed maximum of centered log-characteristic values](wigner-log-characteristic-soft-maximum.md)
- [Diagonal resolvent bounds under one-entry scaling](wigner-one-entry-resolvent-bound.md)

## Proof depends on

- [Resolvent, Schur complement and Ward identity](../../local-laws-and-rigidity/resolvent-schur-complement-and-ward-identity.md)

## Proof sketch

Only the resolvent integral in $\widetilde\alpha_z$ depends on the matrix. For $G=G_X(E+i\eta)$ with $\eta>0$, differentiation gives $\partial_{ab}G=-GV_{ab}G$ and

$$
\partial_{ab}^k\operatorname{Tr}G=(-1)^k k!\operatorname{Tr}\bigl(G(V_{ab}G)^k\bigr).
$$

Expanding the coordinate matrices reduces each trace term to $k-1$ resolvent entries on $\{a,b\}$ and one entry of $G^2$ on those indices. Cauchy–Schwarz and the Ward identity bound $|(G^2)_{ij}|$ by $\eta^{-1}(\operatorname{Im}G_{ii}\operatorname{Im}G_{jj})^{1/2}$ for $i,j\in\{a,b\}$. Thus the absolute trace derivative is at most $C_k\eta^{-1}(|G_{aa}|+|G_{bb}|+|G_{ab}|)^k$, with $C_k$ depending only on $k$. This uses the symmetric-coordinate derivative, including both off-diagonal positions.

The local law (2.8) and the one-entry resolvent expansion give the entrywise control used in (5.15), yielding a trace derivative bound of $C\varphi_N^{10k}/\eta$ on the good event for $N^{-1}\le\eta\le1$. To make this estimate simultaneous along the integration contour at fixed $E$, apply the pointwise estimates on a mesh of spacing at most $N^{-3}$, taking the failure exponent larger to absorb the polynomial mesh size. The resolvent identity gives $\|G_X(E+i\eta)-G_X(E+i\eta')\|\le N^2|\eta-\eta'|$ on that interval, uniformly in the scaled matrix. For $\eta\ge1$ use $\|G\|\le\eta^{-1}$. Integrating from $x$ to $N^{100}$ gives $C\varphi_N^{10k}\log N\le C'\varphi_N^{11k}$. For the deterministic bound, use $\|G\|\le\eta^{-1}$ on the whole contour; integrating the resulting bound $C_k\eta^{-k-1}$ from $x\ge N^{-1}$ gives a polynomial in $N$.

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal Rigidity and Maximum of the Characteristic Polynomial of Wigner Matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), §5.1, Lemma 5.5, (5.11)–(5.16), and §2, (2.8), (2.13)–(2.15).
