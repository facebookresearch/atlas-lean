# Recursion operators of the truncated 2D stochastic Burgers resolvent

In the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md), let $\lambda>0$, $N\in\mathbb N$, let $\mathfrak n^N\in\Gamma L^2_2$ be the second-chaos vector defined there (the source's (3.2)), and for $k\ge2$ let $\mathfrak h^{N,k}$ solve the truncated generator equation $(\lambda-\mathcal L^N_k)\mathfrak h^{N,k}=\mathfrak n^N$, where $\mathcal L^N_k$ is the generator compressed to the chaoses of degree at most $k$. Then for all $k\ge2$

$$\langle\mathfrak n^N,\mathfrak h^{N,k}\rangle=\bigl\langle\mathfrak n^N,\bigl((\lambda-\mathcal L_0)+\mathcal H_k^N\bigr)^{-1}\mathfrak n^N\bigr\rangle,$$

with the recursion operators $\mathcal H_k^N$ of the parameter page. This is Lemma 3.5 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 9; see Sources). Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md).

## Depends on

- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)
- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)

## Proof depends on

- [Positivity and chaos preservation of the 2D stochastic Burgers recursion operators](positivity-of-the-2d-burgers-recursion-operators.md), which makes the operators inverted below invertible.
- Solving the truncated equation $(\lambda-\mathcal L_k^N)\mathfrak h^{N,k}=\mathfrak n^N$ chaos by chaos, from the top chaos down, the equations are

    $$(\lambda-\mathcal L_0)\mathfrak h_k-\mathcal A_+^N\mathfrak h_{k-1}=0,$$

    $$(\lambda-\mathcal L_0)\mathfrak h_j-\mathcal A_+^N\mathfrak h_{j-1}-\mathcal A_-^N\mathfrak h_{j+1}=0\quad(2<j<k),$$

    $$(\lambda-\mathcal L_0)\mathfrak h_2-\mathcal A_+^N\mathfrak h_1-\mathcal A_-^N\mathfrak h_3=\mathfrak n^N,\qquad(\lambda-\mathcal L_0)\mathfrak h_1-\mathcal A_-^N\mathfrak h_2=0$$

    (the source's (3.5)); eliminating the higher chaoses one at a time produces the operators $\mathcal H_k^N$ and gives

    $$\mathfrak h_2^{N,k}=\bigl((\lambda-\mathcal L_0)+\mathcal H_k^N-\mathcal A_+^N(\lambda-\mathcal L_0)^{-1}\mathcal A_-^N\bigr)^{-1}\mathfrak n^N$$

    (its (3.6)).
- The operators $\mathcal A_+^N$, $\mathcal A_-^N$ and $\mathcal L_0$ preserve the subspace of vectors supported on wave-vectors with $\sum_ik_i=0$ and its orthogonal complement, and $\mathcal A_-^N$ vanishes on the intersection of that subspace with the second chaos; since $\mathfrak n^N$ lies in that intersection, the term $\mathcal A_+^N(\lambda-\mathcal L_0)^{-1}\mathcal A_-^N$ drops out of (3.6), which is the displayed equality (its (3.7) and Lemma 3.5).

## Expansion

Break the proof down: state the elimination of the higher chaoses and the formula for $\mathfrak h_2^{N,k}$, and the invariance of the zero-total-momentum subspace.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: §3, Definition 3.3, Lemma 3.5 and (3.4)–(3.7), pp. 8–9. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
