# Determinantal structure of GUE eigenvalues with the Hermite kernel

The eigenvalues of an $N \times N$ GUE matrix form a determinantal point process whose kernel is the Hermite Christoffel–Darboux kernel $K_N$.

Let $H_N$ be an $N \times N$ normalized GUE random matrix with eigenvalues $\lambda_1, \dots, \lambda_N$, and let $(\psi_k)_{k \ge 0}$ be the orthonormal Hermite oscillator wavefunctions on $L^2(\mathbb{R}, dx)$ associated with weight $e^{-x^2/2}$. Then the unordered eigenvalue point process $\Xi_N = \sum_{i=1}^N \delta_{\lambda_i}$ is determinantal on $\mathbb{R}$ with projection kernel $K_N(x, y) = \sqrt{N}\, \tilde{K}_N(\sqrt{N} x, \sqrt{N} y)$, where $\tilde{K}_N(u, v) = \sum_{k=0}^{N-1} \psi_k(u) \psi_k(v)$ obeys the Christoffel–Darboux identity.

## Depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Continuum determinantal point process](continuum-determinantal-point-process.md)

## Proof depends on

- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)
- [Continuum determinantal point process](continuum-determinantal-point-process.md)

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 3, Section 3.2, Definition 3.2.1 and Lemma 3.2.2.
- T. Tao, *Topics in Random Matrix Theory*, Graduate Studies in Mathematics 132, American Mathematical Society (2012), [AMS](https://doi.org/10.1090/gsm/132), Chapter 2, Section 2.6, Theorem 2.6.4.
