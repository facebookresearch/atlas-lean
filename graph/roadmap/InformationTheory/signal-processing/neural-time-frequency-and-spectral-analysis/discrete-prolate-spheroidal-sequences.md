# Slepian discrete prolate spheroidal sequences (DPSS)

Slepian's discrete prolate spheroidal sequences (DPSS) are the orthonormal eigenvectors of the finite Toeplitz sinc spectral-concentration matrix, forming a family of mutually orthogonal data tapers for multitaper analysis.

**Definition.** Fix a sample length $N \ge 1$ and a half-bandwidth parameter $W \in (0, 1/2)$. Define the real symmetric $N \times N$ Toeplitz **spectral-concentration matrix** $T(N, W)$ by

$$
T(N, W)_{m,n} = \begin{cases} 2 W, & m = n, \\[4pt] \dfrac{\sin\bigl(2\pi W (m - n)\bigr)}{\pi (m - n)}, & m \ne n, \end{cases} \qquad m, n \in \{0, \dots, N - 1\}.
$$

Because $T(N, W)$ is real symmetric, it admits an orthonormal eigenbasis $\{v^{(k)}(N, W)\}_{k=0}^{N-1} \subset \mathbb{R}^N$ with real eigenvalues ordered non-increasingly:

$$
T(N, W)\,v^{(k)}(N, W) = \lambda_k(N, W)\,v^{(k)}(N, W), \qquad \lambda_0(N, W) \ge \lambda_1(N, W) \ge \dots \ge \lambda_{N-1}(N, W).
$$

The **discrete prolate spheroidal sequences (DPSS)** or **Slepian tapers** are these unit-norm orthonormal eigenvectors, normalized by Slepian's convention $\sum_{n=0}^{N-1} v_n^{(k)}(N, W)^2 = 1$, $\sum_{n=0}^{N-1} v_n^{(k)}(N, W) \ge 0$ and $\sum_{n=0}^{N-1} (N - 1 - 2n)\,v_n^{(k)}(N, W) \ge 0$ for every $k$ (Slepian 1978, §2.2, p. 1376, Equations (19)–(20)).

## Remarks

The source's claims beyond the statement above. On the eigenvalues $\lambda_k(N, W)$, Slepian (1978, p. 1374): "They are distinct, real and positive".

## Sources

- D. Slepian, "Prolate spheroidal wave functions, Fourier analysis, and uncertainty — V: The discrete case", *Bell System Technical Journal* 57(5) (1978), 1371–1430, Section 2.2, Equations (18)–(20), p. 1376, [doi:10.1002/j.1538-7305.1978.tb02104.x](https://doi.org/10.1002/j.1538-7305.1978.tb02104.x).
- D. B. Percival and A. T. Walden, *Spectral Analysis for Physical Applications: Multitaper and Conventional Univariate Techniques*, Cambridge University Press, 1993, Section 8.2–8.3, [doi:10.1017/CBO9780511622762](https://doi.org/10.1017/CBO9780511622762).
