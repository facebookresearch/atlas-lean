# Iterative bounds for the recursion operators of the 2D stochastic Burgers resolvent

In the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md) and with the [recursion operators](recursion-operators-of-the-truncated-2d-burgers-resolvent.md) $\mathcal H_k=\mathcal H_k^N$: for every $\delta\in(0,1)$, every $\lambda>0$, every $N$ and every integer $k\ge0$,

$$\mathcal H_{2k+3}\le c_{2k+3}\Bigl((-\mathcal L_0^{\mathfrak w})\,\mathcal S_{2k+3}^N+f_{2k+3}(\mathcal N)(-\mathcal L_0)\Bigr),$$

$$\mathcal H_{2k+2}\ge c_{2k+2}\Bigl((-\mathcal L_0^{\mathfrak w})\,\mathcal S_{2k+2}^N-\frac{1}{(\mathcal N+k)^{1+\delta}}(-\mathcal L_0)\Bigr),$$

in the ordering of operators on the Fock space, where the constants $c_k$ are those of the parameter page, which satisfy $c_{2k+1}>1$ and $c_{2k+2}<1$, and the $\delta$ of the second bound is the one used to define the $\mathcal S_k$ and the $c_k$. This is Theorem 4.5 (iterative bounds) of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 10; see Sources). Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md).

## Remarks

The source's claims beyond the statement above. "Note that compared to the structure in previous works ([CHST22], [CET23]), the upper and lower bounds are now split into a part multiplying the skew Laplacian $\mathcal L_0^{\mathfrak w}$ and a part multiplying the full Laplacian $\mathcal L_0$. The second part is used to estimate the off-diagonals, i.e. we do not absorb them into the diagonal terms, but keep them separate." (after Theorem 4.5, p. 10). "Remark 4.6. The two inequalities on odd and even terms of the sequence $(c_k)_{k\ge2}$ can be checked by induction, separately on odd and even terms, after distinguishing the two cases $|\mathfrak w|>1$ and $|\mathfrak w|<1$. Also, note that $\sum_k\frac1{2k^{1+\delta}}$ is summable. This implies that, as $k\to\infty$, $c_{2k+1}$ and $c_{2k+2}$ converge to two positive and finite limits, respectively larger and smaller than $1$." (p. 10). The refereed version of the source was not opened to check the wording.

## Depends on

- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)
- [Recursion operators of the truncated 2D stochastic Burgers resolvent](recursion-operators-of-the-truncated-2d-burgers-resolvent.md)

## Proof depends on

- [Diagonal and off-diagonal decomposition of the 2D stochastic Burgers quadratic form](diagonal-and-off-diagonal-decomposition-for-2d-burgers.md)
- [Bound on the diagonal term of the 2D stochastic Burgers quadratic form](diagonal-term-bound-for-2d-burgers.md)
- [Bounds on the off-diagonal terms of the 2D stochastic Burgers quadratic form](off-diagonal-term-bounds-for-2d-burgers.md)
- [Replacement of the 2D stochastic Burgers diagonal sum by an integral](sum-to-integral-replacement-for-the-2d-burgers-diagonal-sum.md)
- [Estimate of the 2D stochastic Burgers diagonal integral](integral-estimate-for-the-2d-burgers-diagonal-sum.md)
- [Inversion reverses the order of positive self-adjoint operators](../../../../Analysis/operator-algebras/operator-monotone-and-operator-convex-functions/inversion-reverses-order-of-positive-operators.md)
- [Positivity and chaos preservation of the 2D stochastic Burgers recursion operators](positivity-of-the-2d-burgers-recursion-operators.md)
- The proof is an induction on $k$ in two alternating steps, written separately in the source (pp. 14–19). The starting step is the lower bound for $\mathcal H_2=0$, which holds for any $c_2>0$ because $f_2>1$ makes the right-hand side negative. In the first step the lower bound for $\mathcal H_{2k+2}$ follows from the upper bound for $\mathcal H_{2k+1}$: by the order reversal of inverses (the inversion page above) one has $\mathcal H_{2k+2}\ge(\mathcal A_+^N)^*\mathcal Z_{2k+1}\mathcal A_+^N$ with

    $$\mathcal Z_{2k+1}=\Bigl(\lambda-\mathcal L_0+c_{2k+1}\bigl[(-\mathcal L_0^{\mathfrak w})\mathcal S_{2k+1}^N+f_{2k+1}(\mathcal N)(-\mathcal L_0)\bigr]\Bigr)^{-1},$$

    diagonal in Fourier; the quadratic form is split into diagonal and off-diagonal parts, the diagonal part is bounded below by the sum estimate of the replacement lemmas together with the diagonal-term bound, and the off-diagonal parts are bounded above, the two being combined with the triangle inequality and the coefficients compared with $c_{2k+2}$ and $(\mathcal N+k)^{-1-\delta}$ for $K$ large. In the second step the upper bound for $\mathcal H_{2k+3}$ follows in the same way from the lower bound for $\mathcal H_{2k+2}$, now with the upper sum estimate and the coefficient inequality $|\mathfrak w|^2c_{2k+2}\le1/\pi$ checked in the source's (4.29).

## Expansion

Break the proof down: state the inductive lower step and the inductive upper step as separate statements, each with the hypotheses of the diagonal and off-diagonal bounds that it checks, and the coefficient inequalities that identify $c_{2k+2}$, $c_{2k+3}$, $f_{2k+3}$ and $(\mathcal N+k)^{-1-\delta}$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: §4, Theorem 4.5 and Remark 4.6, p. 10, with its proof on pp. 14–19. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
