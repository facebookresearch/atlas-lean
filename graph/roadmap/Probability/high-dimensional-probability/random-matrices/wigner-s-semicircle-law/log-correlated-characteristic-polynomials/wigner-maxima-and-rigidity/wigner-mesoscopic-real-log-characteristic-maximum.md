# Mesoscopic real-part maximum of Wigner log-characteristic polynomials

**Theorem (Bourgade–Lopatto–Zeitouni, Remark 1.12, (1.12)).** Let $(H_N)_{N\ge3}$ be a sequence of real symmetric $N\times N$ Wigner matrices. In each matrix the upper-triangular entries are independent and centered, with variance $1/N$ off the diagonal and $b/N$ on the diagonal for a fixed $b>0$. Assume uniform subexponential entry tails: there is a $c>0$ such that $\mathbb P(|\sqrt N(H_N)_{ij}|>s)\le c^{-1}\exp(-s^c)$ for every $N,i,j$ and $s>0$. Let $\lambda_1^{(N)},\ldots,\lambda_N^{(N)}$ be the eigenvalues of $H_N$. With $\rho_{\mathrm{sc}}(x)=(2\pi)^{-1}\sqrt{4-x^2}$ on $[-2,2]$ and zero elsewhere, put

$$
F_N(E)=\sum_{j=1}^N\log|E-\lambda_j^{(N)}|-N\int_{-2}^2\log|E-x|\rho_{\mathrm{sc}}(x)\,\mathrm dx,\qquad E\in\mathbb R,
$$

where $\log 0=-\infty$. Fix $0<\kappa<2$ and $0<\alpha<1$. For deterministic intervals $I_N\subset[-2+\kappa,2-\kappa]$ of positive length $|I_N|$, assume $\log|I_N|/\log N\to-1+\alpha$ as $N\to\infty$. Then

$$
\frac{\sup_{E\in I_N}F_N(E)}{\sqrt{2}\log N}\xrightarrow{\mathbb P}\alpha.
$$

## Depends on

- [Wigner matrices with subexponential entry tails](subexponential-wigner-matrix-family.md)
- [Logarithm of the characteristic polynomial of a random matrix](../log-characteristic-polynomial-field.md)

## Sources

- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Definition 1.1 and (1.4)–(1.5), pp. 163–164; Remark 1.12, (1.12), p. 168.
