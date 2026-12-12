# Iterative bounds for the recursion operators of the 2D stochastic Burgers resolvent, as a statement

This is the statement that, in the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md) and with the [recursion operators](recursion-operators-of-the-truncated-2d-burgers-resolvent.md) $\mathcal H_k=\mathcal H_k^N$, for every $\delta\in(0,1)$, every $\lambda>0$, every $N$ and every integer $k\ge0$,

$$\mathcal H_{2k+3}\le c_{2k+3}\Bigl((-\mathcal L_0^{\mathfrak w})\,\mathcal S_{2k+3}^N+f_{2k+3}(\mathcal N)(-\mathcal L_0)\Bigr),$$

$$\mathcal H_{2k+2}\ge c_{2k+2}\Bigl((-\mathcal L_0^{\mathfrak w})\,\mathcal S_{2k+2}^N-\frac{1}{(\mathcal N+k)^{1+\delta}}(-\mathcal L_0)\Bigr),$$

in the ordering of operators on the Fock space. Compared with the preceding works of Cannizzaro, Haunschmid-Sibitz and Toninelli and of Cannizzaro, Erhard and Toninelli, the bounds are split into a part multiplying the skew Laplacian and a part multiplying the full Laplacian, the second being used for the off-diagonal terms. The notation, including how the source's Laplace variable $\lambda$ and vector $\mathfrak w$ correspond to the folder's $\mu$ and $\lambda\mathfrak w$, is that of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). It has been claimed in G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://arxiv.org/abs/2404.07728v2), arXiv:2404.07728v2 (2 December 2024; a preprint) as Theorem 4.5 (arXiv v2, 2 December 2024). The source is a preprint; no published version is listed.

## Depends on

- [Parameters and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)
- [Recursion operators of the truncated 2D stochastic Burgers resolvent, as a statement](recursion-operators-of-the-truncated-2d-burgers-resolvent.md)

## Proof depends on

- [Diagonal and off-diagonal decomposition of the 2D stochastic Burgers quadratic form, as a statement](diagonal-and-off-diagonal-decomposition-for-2d-burgers.md)
- [Bound on the diagonal term of the 2D stochastic Burgers quadratic form, as a statement](diagonal-term-bound-for-2d-burgers.md)
- [Bounds on the off-diagonal terms of the 2D stochastic Burgers quadratic form, as a statement](off-diagonal-term-bounds-for-2d-burgers.md)
- [Replacement of the diagonal sum by an integral, as a statement](sum-to-integral-replacement-for-the-2d-burgers-diagonal-sum.md)
- [Estimate of the diagonal integral, as a statement](integral-estimate-for-the-2d-burgers-diagonal-sum.md)
- The proof is an induction on $k$ in two alternating steps, written separately in the source (pp. 14–19). The starting step is the lower bound for $\mathcal H_2=0$, which holds for any $c_2>0$ because $f_2>1$ makes the right-hand side negative. In the first step the lower bound for $\mathcal H_{2k+2}$ follows from the upper bound for $\mathcal H_{2k+1}$: by the order reversal of inverses of positive operators (the source's Lemma 4.4, which it calls well known) one has $\mathcal H_{2k+2}\ge(\mathcal A_+^N)^*\mathcal Z_{2k+1}\mathcal A_+^N$ with $\mathcal Z_{2k+1}=\bigl(\lambda-\mathcal L_0+c_{2k+1}[(-\mathcal L_0^{\mathfrak w})\mathcal S_{2k+1}^N+f_{2k+1}(\mathcal N)(-\mathcal L_0)]\bigr)^{-1}$, diagonal in Fourier; the quadratic form is split into diagonal and off-diagonal parts, the diagonal part is bounded below by the sum estimate of the replacement lemmas together with the diagonal-term bound, and the off-diagonal parts are bounded above, the two being combined with the triangle inequality and the coefficients compared with $c_{2k+2}$ and $(\mathcal N+k)^{-1-\delta}$ for $K$ large. In the second step the upper bound for $\mathcal H_{2k+3}$ follows in the same way from the lower bound for $\mathcal H_{2k+2}$, now with the upper sum estimate and the coefficient inequality $|\mathfrak w|^2c_{2k+2}\le1/\pi$ checked in the source's (4.29).

## Expansion

Break the proof down: state the inductive lower step and the inductive upper step as separate statements, each with the hypotheses of the diagonal and off-diagonal bounds that it checks, and the coefficient inequalities that identify $c_{2k+2}$, $c_{2k+3}$, $f_{2k+3}$ and $(\mathcal N+k)^{-1-\delta}$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://arxiv.org/abs/2404.07728v2), arXiv:2404.07728v2 (2 December 2024; a preprint): §4, Theorem 4.5 and Remark 4.6, p. 10, with its proof on pp. 14–19 (version of 2 December 2024).
