# Diagonal and off-diagonal decomposition of the 2D stochastic Burgers quadratic form

This is the statement that the following holds in the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). Let $\mathcal Z$ be a diagonal operator on the Fock space $\Gamma L^2$ with Fourier multiplier $\zeta=(\zeta_n)_{n}$, that is $\zeta_n$ is a function of $k_{1:n}$ acting on the $n$-th chaos, and let $\mathbb J^N_{\ell,m}=\mathbb 1_{\{0<|\ell|\le N,\;0<|m|\le N,\;0<|\ell+m|\le N\}}$. Then for every $\varphi\in\Gamma L^2_n$

$$\bigl\langle(\mathcal A_+^N)^*\mathcal Z\mathcal A_+^N\varphi,\varphi\bigr\rangle=\bigl\langle\cdot\bigr\rangle_{\rm Diag}+\bigl\langle\cdot\bigr\rangle_{\rm off_1}+\bigl\langle\cdot\bigr\rangle_{\rm off_2},$$

where the three terms are

$$\tfrac{n!\,n}{2\pi^2}\sum_{k_{1:n}}(\mathfrak w\cdot k_1)^2\,\overline{\hat\varphi(k_{1:n})}\hat\varphi(k_{1:n})\sum_{\ell+m=k_1}\mathbb J^N_{\ell,m}\,\zeta_{n+1}(\ell,m,k_{2:n}),$$

$$\tfrac{n!\,n(n-1)}{\pi^2}\sum_{k_{1:n+1}}(\mathfrak w\cdot(k_1+k_2))(\mathfrak w\cdot(k_1+k_3))\,\overline{\hat\varphi(k_1+k_2,k_3,k_{4:n+1})}\,\hat\varphi(k_1+k_3,k_2,k_{4:n+1})\,\mathbb J^N_{k_1,k_2}\mathbb J^N_{k_1,k_3}\,\zeta_{n+1}(k_{1:n+1}),$$

$$\tfrac{n!\,n(n-1)(n-2)}{4\pi^2}\sum_{k_{1:n+1}}(\mathfrak w\cdot(k_1+k_2))(\mathfrak w\cdot(k_3+k_4))\,\overline{\hat\varphi(k_1+k_2,k_{3:4},k_{5:n+1})}\,\hat\varphi(k_3+k_4,k_{1:2},k_{5:n+1})\,\mathbb J^N_{k_1,k_2}\mathbb J^N_{k_3,k_4}\,\zeta_{n+1}(k_{1:n+1}).$$

The notation, including how the source's Laplace variable $\lambda$ and vector $\mathfrak w$ correspond to the folder's $\mu$ and $\lambda\mathfrak w$, is that of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). This is Lemma 4.7 of G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked; the source says that the decomposition is the one used in the proof of Lemma 2.5 of Cannizzaro, Gubinelli and Toninelli, *Gaussian fluctuations for the stochastic Burgers equation in dimension $d\ge2$*, Comm. Math. Phys. 405 (2024), and refers to Lemma 3.6 of Cannizzaro, Erhard and Toninelli, Comm. Pure Appl. Math. 76 (2023), for the combinatorics of the factors.

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- The source gives no proof: it takes the decomposition from Cannizzaro, Gubinelli and Toninelli, Lemma 2.5, and the counting of the pairings, which gives the three prefactors, from Cannizzaro, Erhard and Toninelli, Lemma 3.6. The terms come from expanding $\langle\mathcal Z\mathcal A_+^N\varphi,\mathcal A_+^N\varphi\rangle$ with the explicit kernel of $\mathcal A_+^N$ (the [Fock-space page](fock-space-generator-decomposition.md)); the source does not repeat the expansion.

## Expansion

Break the proof down: write the Fourier kernel of $\mathcal A_+^N\varphi$ in the Burgers case, expand the quadratic form, and count the pairings of each of the three types with their prefactors $n!\,n/(2\pi^2)$, $n!\,n(n-1)/\pi^2$ and $n!\,n(n-1)(n-2)/(4\pi^2)$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked: §4, Lemma 4.7, (4.10)–(4.12), p. 11.
