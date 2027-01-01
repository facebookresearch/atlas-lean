# DPSS transition count from a singular-value threshold

**Lemma (Karnik–Romberg–Davenport, Section 4.1, Lemma 1).** Let $T=T(N,W)$ be the prolate matrix of size $N\ge 1$ and half-bandwidth $0<W<1/2$, with eigenvalues $\lambda_0,\ldots,\lambda_{N-1}$. Fix $0<\varepsilon<1/2$ and an integer $0\le r<N$. Suppose that for some integer $L_0\ge 1$ there are real $2L\times N$ matrices $X_L$ for all integers $L\ge L_0$ such that

$$
\lim_{L\to\infty}\left\|(T-T^2)-X_L^{\mathsf T}X_L\right\|_{\mathrm F}=0,
\qquad
\sigma_{r+1}(X_L)\le\sqrt{\varepsilon(1-\varepsilon)}\quad(L\ge L_0).
$$

Here $\|\cdot\|_{\mathrm F}$ is the Frobenius norm and $\sigma_j$ denotes the $j$th largest singular value, set to zero if $j>\min(2L,N)$. Then

$$
\#\{k\in\{0,\ldots,N-1\}:\varepsilon<\lambda_k<1-\varepsilon\}\le r.
$$

The $(r+1)$st largest eigenvalue of $X_L^{\mathsf T}X_L$ is $\sigma_{r+1}(X_L)^2$. Passing to the limit bounds the $(r+1)$st largest eigenvalue of $T-T^2$ by $\varepsilon(1-\varepsilon)$. The eigenvalues of $T-T^2$ are the values $\lambda_k(1-\lambda_k)$, and one exceeds this threshold exactly when $\varepsilon<\lambda_k<1-\varepsilon$.

## Depends on

- [Slepian discrete prolate spheroidal sequences (DPSS)](discrete-prolate-spheroidal-sequences.md)

## Sources

- S. Karnik, J. Romberg and M. A. Davenport, “Improved bounds for the eigenvalues of prolate spheroidal wave functions and discrete prolate spheroidal sequences,” *Applied and Computational Harmonic Analysis* 55 (2021), 97–128, [doi:10.1016/j.acha.2021.04.005](https://doi.org/10.1016/j.acha.2021.04.005), Section 4.1, Lemma 1 ([arXiv:2006.00427v2, p. 10](https://arxiv.org/pdf/2006.00427v2#page=10)).
