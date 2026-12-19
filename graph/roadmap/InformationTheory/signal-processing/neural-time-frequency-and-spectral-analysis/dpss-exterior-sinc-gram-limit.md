# Exterior sinc Gram limit for the DPSS prolate matrix

**Lemma (Karnik–Romberg–Davenport, Section 4.2, equations (7)–(8)).** Let $N\ge 1$ be an integer and $0<W<1/2$. Define $g_W(0)=2W$ and $g_W(j)=\sin(2\pi Wj)/(\pi j)$ for nonzero integers $j$. Let $T$ be the $N\times N$ prolate matrix with entries $T[m,n]=g_W(m-n)$ for $0\le m,n<N$. For each integer $L\ge 1$, let $X_L$ have rows indexed by $\{-L,\ldots,-1\}\cup\{N,\ldots,N+L-1\}$ and columns indexed by $n=0,\ldots,N-1$, with entries $X_L[\ell,n]=g_W(\ell-n)$. Then

$$
\lim_{L\to\infty}\left\|(T-T^2)-X_L^{\mathsf T}X_L\right\|_{\mathrm F}=0,
$$

where $\|\cdot\|_{\mathrm F}$ is the Frobenius norm.

The full sinc sum $\sum_{\ell\in\mathbb Z}g_W(\ell-m)g_W(\ell-n)$ equals $T[m,n]$. Its terms with $0\le\ell<N$ give $(T^2)[m,n]$. The remaining sum converges absolutely, so the truncated Gram matrices converge entrywise and hence in Frobenius norm.

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)

## Sources

- S. Karnik, J. Romberg and M. A. Davenport, “Improved bounds for the eigenvalues of prolate spheroidal wave functions and discrete prolate spheroidal sequences,” *Applied and Computational Harmonic Analysis* 55 (2021), 97–128, [doi:10.1016/j.acha.2021.04.005](https://doi.org/10.1016/j.acha.2021.04.005), Section 4.2, equations (7)–(8) ([arXiv:2006.00427v2, p. 11](https://arxiv.org/pdf/2006.00427v2#page=11)).
