# Recursion operators of the truncated 2D stochastic Burgers resolvent

This is the statement that the following holds for the regularized 2D conservative stochastic Burgers equation, in the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). Let $\lambda>0$, $N\in\mathbb N$, let $\mathfrak n^N\in\mathcal H_2$ be the second-chaos vector defined on the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md) (the source's (3.2)), and for $k\ge2$ let $\mathfrak h^{N,k}$ solve the truncated generator equation $(\lambda-\mathcal L^N_k)\mathfrak h^{N,k}=\mathfrak n^N$, where $\mathcal L^N_k$ is the generator compressed to the chaoses of degree at most $k$. Define $\mathcal H_2^N=0$ and, for $k\ge3$,

$$\mathcal H_k^N=(\mathcal A_+^N)^*\bigl(\lambda-\mathcal L_0+\mathcal H_{k-1}^N\bigr)^{-1}\mathcal A_+^N.$$

Then each $\mathcal H_k^N$ with $k\ge3$ is positive definite (and $\mathcal H_2^N=0$), each maps every chaos into itself, and for all $k\ge2$

$$\langle\mathfrak n^N,\mathfrak h^{N,k}\rangle=\bigl\langle\mathfrak n^N,\bigl((\lambda-\mathcal L_0)+\mathcal H_k^N\bigr)^{-1}\mathfrak n^N\bigr\rangle.$$

The notation, including how the source's Laplace variable $\lambda$ and vector $\mathfrak w$ correspond to the folder's $\mu$ and $\lambda\mathfrak w$, is that of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). These are Lemmas 3.4 and 3.5 of G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked. Its Lemma 3.4 restates Lemma 3.2 of Cannizzaro, Erhard and Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), which proves it for the AKPZ operators.

## Depends on

- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)
- [Green–Kubo bulk diffusivity and Laplace-transform resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md)

## Proof depends on

- Solving the truncated equation $(\lambda-\mathcal L_k^N)\mathfrak h^{N,k}=\mathfrak n^N$ chaos by chaos, from the top chaos down, the equations are $(\lambda-\mathcal L_0)\mathfrak h_k-\mathcal A_+^N\mathfrak h_{k-1}=0$, then $(\lambda-\mathcal L_0)\mathfrak h_j-\mathcal A_+^N\mathfrak h_{j-1}-\mathcal A_-^N\mathfrak h_{j+1}=0$ for $2<j<k$, and $(\lambda-\mathcal L_0)\mathfrak h_2-\mathcal A_+^N\mathfrak h_1-\mathcal A_-^N\mathfrak h_3=\mathfrak n^N$ and $(\lambda-\mathcal L_0)\mathfrak h_1-\mathcal A_-^N\mathfrak h_2=0$ (the source's (3.5)); eliminating the higher chaoses one at a time produces the operators $\mathcal H_k^N$ and gives $\mathfrak h_2^{N,k}=\bigl((\lambda-\mathcal L_0)+\mathcal H_k^N-\mathcal A_+^N(\lambda-\mathcal L_0)^{-1}\mathcal A_-^N\bigr)^{-1}\mathfrak n^N$ (its (3.6)).
- The operators $\mathcal A_+^N$, $\mathcal A_-^N$ and $\mathcal L_0$ preserve the subspace of vectors supported on wave-vectors with $\sum_ik_i=0$ and its orthogonal complement, and $\mathcal A_-^N$ vanishes on the intersection of that subspace with the second chaos; since $\mathfrak n^N$ lies in that intersection, the term $\mathcal A_+^N(\lambda-\mathcal L_0)^{-1}\mathcal A_-^N$ drops out of (3.6), which is the displayed equality (its (3.7) and Lemma 3.5).
- Positive definiteness of $\mathcal H_k^N$ for $k\ge3$ and chaos preservation of $\mathcal H_k^N$ is Lemma 3.2 of Cannizzaro–Erhard–Toninelli for AKPZ; the source says that its operators are defined in an analogous way and share the basic properties, and gives no separate proof.

## Expansion

Break the proof down: state the elimination of the higher chaoses and the formula for $\mathfrak h_2^{N,k}$, the invariance of the zero-total-momentum subspace, and the positivity and chaos-preservation of $\mathcal H_k^N$ for the Burgers operators, which the source takes over from the AKPZ case.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked: §3, Definition 3.3, Lemmas 3.4 and 3.5, (3.4)–(3.7), pp. 8–9.
- G. Cannizzaro, D. Erhard and F. Toninelli, *The stationary AKPZ equation: logarithmic superdiffusivity*, Comm. Pure Appl. Math. 76 (2023), 3044–3103, [arXiv:2007.12203](https://arxiv.org/abs/2007.12203), Lemma 3.2.
