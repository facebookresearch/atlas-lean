# Replacement principle for empirical spectral distributions

For each integer $n\ge 1$, let $A_n,B_n\in\mathbb C^{n\times n}$ be deterministic matrices, with empirical spectral distributions $\mu_{A_n}$ and $\mu_{B_n}$. Write $\|C\|_{\mathrm{HS}}^2$ for the sum of squared moduli of the entries of a matrix $C$, and assume

$$
  \sup_{n\ge 1}\frac{\|A_n\|_{\mathrm{HS}}^2+\|B_n\|_{\mathrm{HS}}^2}{n}<\infty.
$$

For $z\in\mathbb C$ outside the union of the spectra of all $A_n$ and $B_n$, define

$$
  D_n(z)=\frac{1}{n}\log|\det(A_n-zI_n)|-\frac{1}{n}\log|\det(B_n-zI_n)|,
$$

where $I_n$ is the identity matrix and $\log$ is the natural logarithm. The excluded set is at most countable. If $D_n(z)\to 0$ for planar Lebesgue-almost every $z$, then for every bounded continuous $f:\mathbb C\to\mathbb R$,

$$
  \int_{\mathbb C} f\,d\mu_{A_n}-\int_{\mathbb C} f\,d\mu_{B_n}\longrightarrow 0.
$$

## Depends on

- [Empirical spectral distribution of a complex matrix](complex-matrix-empirical-spectral-distribution.md)

## Proof depends on

- [The logarithmic potential recovers its measure](laplacian-of-the-logarithmic-potential.md), applied to the kernel $\log|z-w|$ with distributional Laplacian $2\pi\delta_w$ in $z$.

## Proof outline

For either matrix, factoring its characteristic polynomial identifies its normalized log-determinant with the logarithmic potential of its empirical spectral distribution, using the positive-log convention. The sum of squared moduli of the eigenvalues is at most the squared Hilbert–Schmidt norm, as is seen from the diagonal of a unitary triangularization. Consequently the empirical distributions have uniformly bounded second moments and are uniformly tight.

For a compact set $K\subset\mathbb C$, there is a finite constant $C_K$ such that for all $w\in\mathbb C$,

$$
  \int_K |\log|z-w||^2\,d^2z\le C_K(1+|w|^2),
$$

where $d^2z$ is planar Lebesgue measure. For $|z-w|<1$, this follows from the square integrability of the logarithm on the unit disk; on the remainder it follows from boundedness of $K$ and the slow growth of the logarithm. Jensen's inequality and the second-moment bound give a uniform local $L^2$ bound for $D_n$. Combined with almost-everywhere convergence, this gives convergence to zero in $L^1(K)$.

For smooth compactly supported $f$, the distributional identity gives

$$
  \int_{\mathbb C} f\,d(\mu_{A_n}-\mu_{B_n})
  =\frac{1}{2\pi}\int_{\mathbb C}(\Delta f)(z)D_n(z)\,d^2z,
$$

with $\Delta$ the planar Laplacian. The right-hand side tends to zero by local $L^1$ convergence. Uniform approximation gives the result for continuous compactly supported tests, and tightness extends it to bounded continuous tests.

## Sources

- Terence Tao and Van Vu, with an appendix by Manjunath Krishnapur, *Random matrices: Universality of ESDs and the circular law*, Ann. Probab. 38 (2010), 2023–2065 ([published article](https://doi.org/10.1214/10-AOP534); [arXiv manuscript](https://arxiv.org/pdf/0807.4898)). Deterministic, already-normalized specialization of Theorem 2.1, using the moment bounds and local square-integrability estimate in §3, pp. 16 and 21, and the alternate proof in §3.6, p. 22.

## Remarks

Section, result, and page numbers above refer to the arXiv preprint of the published article.
