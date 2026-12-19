# Tightness of the Wigner log-characteristic field along fixed bulk paths

**Lemma (Bourgade–Lopatto–Zeitouni, proof of Corollary A.4(ii)).** Let $(H_N)_{N\ge3}$ be a sequence of real symmetric $N\times N$ Wigner matrices. In each matrix the upper-triangular entries are independent and centered, with variance $1/N$ off the diagonal and $b/N$ on the diagonal for a fixed $b>0$. Assume uniform subexponential entry tails: there is a $c>0$ such that $\mathbb P(|\sqrt N(H_N)_{ij}|>s)\le c^{-1}\exp(-s^c)$ for every $N,i,j$ and $s>0$. Let $\lambda_1^{(N)},\ldots,\lambda_N^{(N)}$ be the eigenvalues of $H_N$. Write $\rho_{\mathrm{sc}}(x)=(2\pi)^{-1}\sqrt{4-x^2}$ on $[-2,2]$ and zero elsewhere. For $\operatorname{Im}z>0$, define

$$
L_N(z)=\sum_{j=1}^N\log(z-\lambda_j^{(N)})-N\int_{-2}^2\log(z-x)\rho_{\mathrm{sc}}(x)\,\mathrm dx,
$$

using the principal logarithm. Fix $0<\kappa<2$ and $0<\eta_1<\eta_2$. If $\mathcal C$ is a fixed smooth path of finite length in $\{z\in\mathbb C:-2+\kappa\le\operatorname{Re}z\le2-\kappa,\ \eta_1\le\operatorname{Im}z\le\eta_2\}$, then the sequence $\bigl(\sup_{z\in\mathcal C}|L_N(z)|\bigr)_{N\ge3}$ is tight.

The proof starts with tightness at a fixed point of the path. Let $m_N$ and $m_{\mathrm{sc}}$ be the Stieltjes transforms of the empirical spectral measure and the semicircle law, with kernel $(x-z)^{-1}$. Bourgade–Lopatto–Zeitouni’s Proposition A.1, (A.1) with moment order $2$, gives

$$
\mathbb E\left[\left|N\bigl(m_N(z)-m_{\mathrm{sc}}(z)\bigr)\right|^2\right]\le\frac{C}{(\operatorname{Im}z)^2}
$$

uniformly on the path for sufficiently large $N$, with $C$ independent of $N$ and $z$. Since $L_N'(z)=-N(m_N(z)-m_{\mathrm{sc}}(z))$, the variation from the fixed point is bounded by the arc-length integral of the absolute value of this derivative. Cauchy–Schwarz and the second-moment bound give a uniform second moment for that integral because the path has fixed length and stays at positive height.

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)
- [Tightness on the real line](../../../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Definition 1.1 and (1.4)–(1.5); Appendix A, Proposition A.1, (A.1), and Corollary A.4(ii), p. 217, with the proof of (ii) in §A.1 ([arXiv version](https://arxiv.org/pdf/2312.13335), pp. 38–39).
