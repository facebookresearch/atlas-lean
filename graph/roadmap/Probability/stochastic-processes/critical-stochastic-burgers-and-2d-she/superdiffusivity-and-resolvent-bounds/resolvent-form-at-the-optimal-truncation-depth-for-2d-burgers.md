# Resolvent form of the 2D stochastic Burgers second-chaos vector at the optimal truncation depth

In the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md): for every $\delta\in(0,1)$ there is a constant $C=C(|\mathfrak w|,\delta)$ such that, for all sufficiently small $\lambda>0$ and all $N\ge\lambda^{-1/2}$, with $\mathfrak n^N$ the second-chaos vector of the parameter page (the source's (3.2)) and $\mathcal L^N$ the generator,

$$\frac1C\bigl(\log\log\log(1+\lambda^{-1})\bigr)^{-3-\delta}\bigl(\log(1+\lambda^{-1})\bigr)^{2/3}\le\bigl\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\bigr\rangle\le C\bigl(\log\log\log(1+\lambda^{-1})\bigr)^{3+\delta}\bigl(\log(1+\lambda^{-1})\bigr)^{2/3}.$$

These are the estimates in the proof of Theorem 1.1 (§5) of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), pp. 20–22; see Sources), which writes the constant as $C(|\mathfrak w|)$; as $\delta$ is fixed before the constant in its statement, the constant may depend on $\delta$. The source states them for every $N$; the proof below gives them for $N\ge\lambda^{-1/2}$, which is all the limits in $N$ use. The [statement page](log-t-two-thirds-superdiffusivity-of-2d-burgers-statement.md) derives the theorem from them. Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). Below, $\mathrm L=\log(1+\lambda^{-1})$, and $\mathcal H_k$ and $\mathcal S_k^N$ are taken at the resolvent parameter $\lambda N^2$.

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- [Iterative bounds for the recursion operators of the 2D stochastic Burgers resolvent](iterative-bounds-for-the-2d-burgers-recursion-operators.md)
- [Second-chaos pairing of the truncated 2D stochastic Burgers resolvent through the recursion operators](recursion-operators-of-the-truncated-2d-burgers-resolvent.md)
- [Finite-chaos truncated generator and alternating continued-fraction resolvent bounds](truncated-generator-resolvent-and-recursive-bounds.md)
- [Replacement of the 2D stochastic Burgers diagonal sum by an integral](sum-to-integral-replacement-for-the-2d-burgers-diagonal-sum.md)
- [Estimate of the 2D stochastic Burgers diagonal integral](integral-estimate-for-the-2d-burgers-diagonal-sum.md)
- By the alternating bounds of the truncated-generator page (the source's Lemma 3.2, first proved as Lemma 2.1 of Landim, Quastel, Salmhofer and Yau, *Superdiffusivity of asymmetric exclusion process in dimensions one and two*, Comm. Math. Phys. 244 (2004), 455–481) and the identification of the truncated resolvent with the recursion operators, $\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\rangle$ is at most $\langle\mathfrak n^N,((\lambda N^2-\mathcal L_0)+\mathcal H_{2k+2})^{-1}\mathfrak n^N\rangle$ and at least $\langle\mathfrak n^N,((\lambda N^2-\mathcal L_0)+\mathcal H_{2k+1})^{-1}\mathfrak n^N\rangle$ for every $k$.
- By the iterative bounds, the lower bound for $\mathcal H_{2k+2}$ and, for $k\ge1$, the upper bound for $\mathcal H_{2k+1}=\mathcal H_{2(k-1)+3}$ can be inserted. The resulting operators are Fourier multipliers on the second chaos and $\widehat{\mathfrak n^N}$ is $\mathbb 1_{\{0<|\ell|\le N\}}$ at $(\ell,-\ell)$, so, with the factor $2!=2$ of the scalar product of $\Gamma L^2_2$, each form is twice a sum over $0<|\ell|\le N$: the source's (4.27) and (4.19) at $n=1$, $k_1=0$ and Laplace variable $\lambda N^2$ (the source writes "$n=2$, $k_{2:n}=0$, $k_1=0$"), with the weight $\mathbb 1_{\{0<|\ell|\le N\}}$ in place of $\mathbb J^N_{\ell,-\ell}$, which vanishes at $k_1=0$. Comparing the denominators summand by summand as in (4.28)–(4.30) and (4.19)–(4.20), with $c_{2k+2}|\mathfrak w|^2\le1/\pi$ (its (4.29)), bounds each sum by a constant multiple of $\tilde{\mathrm S}$ of (A.3) with this weight. The [sum-to-integral](sum-to-integral-replacement-for-the-2d-burgers-diagonal-sum.md) and [integral-estimate](integral-estimate-for-the-2d-burgers-diagonal-sum.md) pages are stated for $k_{1:n}\in(\mathbb Z^2_0)^n$; the source applies them to this weight "following exactly the same steps" (§5, pp. 20–21), and their proofs carry over to it when $\lambda N^2\ge1$ (derived here: Step 5 of the proof of Lemma A.2 uses $\alpha\ge1$). This gives, for each $k$ and each $N\ge\lambda^{-1/2}$, the source's (5.1), an upper bound

    $$\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\rangle\lesssim C(|\mathfrak w|)\,k^{3+\delta}\Bigl(\mathrm L^{\theta_{2k+3}}+k^{\frac92+\frac32\delta}\Bigr),$$

    and (5.3), a lower bound

    $$\langle\mathfrak n^N,(\lambda N^2-\mathcal L^N)^{-1}\mathfrak n^N\rangle\gtrsim\frac{C(|\mathfrak w|)}{k^{3+\delta}}\Bigl(\mathrm L+k^{\frac92+\frac32\delta}\Bigr)^{\theta_{2k+2}}\ge\frac{C(|\mathfrak w|)}{k^{3+\delta}}\,\frac{\mathrm L^{2/3}}{\mathrm L^{\frac23-\theta_{2k+2}}+k^{(\frac92+\frac32\delta)(\frac23-\theta_{2k+2})}}.$$

- The truncation depth is chosen as $k(\lambda)=\lfloor(\log4)^{-1}\log\log\log(1+\lambda^{-1})\rfloor$ (the source's (5.2), typeset with the integer part), which is at least $1$ once $\log\log\log(1+\lambda^{-1})\ge\log4$, that is, for all sufficiently small $\lambda$ (the source notes only that it is at least $0$ when $1+\lambda^{-1}\ge e^e$; the bounds above divide by $k^{3+\delta}$ and use the upper bound for $\mathcal H_{2(k-1)+3}$, so $k\ge1$ is needed). By the closed form of the parameter page, $\theta_{2k+3}-\frac23=\frac13\,4^{-k}$ and $\frac23-\theta_{2k+2}=\frac23\,4^{-k}$, and $4^{-k(\lambda)}\lesssim1/\log\mathrm L$ since $4^{(\log4)^{-1}\log\log\mathrm L}=\log\mathrm L$. Hence $\mathrm L^{\theta_{2k+3}-2/3}$ and $\mathrm L^{2/3-\theta_{2k+2}}$ are bounded by absolute constants (the source states $\sqrt[3]{e}$; with the integer part in $k(\lambda)$ the closed form gives a larger absolute constant, for example $e^{8/3}$ for the second, and only uniform boundedness is used), $k(\lambda)^{(\frac92+\frac32\delta)(\frac23-\theta_{2k+2})}$ is bounded (the source: by $\sqrt[6]{e}$), $k(\lambda)^{\frac{15}2+\frac52\delta}\mathrm L^{-2/3}\to0$ as $\lambda\to0$, and $k(\lambda)^{3+\delta}\le(\log\log\log(1+\lambda^{-1}))^{3+\delta}$. Inserted in the two bounds above, this gives the displayed estimates.

## Expansion

Break the proof down: state the evaluation of the resolvent form at $\mathfrak n^N$ as twice the diagonal sum for the upper and the lower bound separately, the resulting bound for each $k$, and the estimates of $\theta_{2k+3}$, $\theta_{2k+2}$ and the powers of $k$ at $k(\lambda)$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024): §5, proof of Theorem 1.1, (5.1)–(5.3), pp. 20–22. Numbering and page numbers are those of arXiv:2404.07728v2; the article is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249).
- C. Landim, J. Quastel, M. Salmhofer and H. T. Yau, *Superdiffusivity of asymmetric exclusion process in dimensions one and two*, Comm. Math. Phys. 244 (2004), 455–481, Lemma 2.1 (as cited by the source).
