# Estimate of the 2D stochastic Burgers diagonal integral

With $\tilde{\mathrm S}$, $\alpha=\lambda+|k_{1:n}|^2$, $\mathrm L^N_{k+1}$ and $C_{\rm Diag}$ as in the [sum-to-integral replacement](sum-to-integral-replacement-for-the-2d-burgers-diagonal-sum.md) page, and $\mathfrak w\in\mathbb R^2\setminus\{0\}$ (the bounds contain $|\mathfrak w|^{-1}$), the following holds uniformly in $\lambda>0$, $z>1$, $k_{1:n}\in(\mathbb Z^2_0)^n$ and $N\in\mathbb N$. For every even $k\ge2$

$$\tilde{\mathrm S}\le\frac{3\pi}{2|\mathfrak w|}\Bigl(1+\frac{|\mathfrak w|\,C_{\rm Diag}}{z^{\theta_{k+1}}}\Bigr)\mathrm L^N_{k+1}(\alpha,z),$$

and for every odd $k\ge3$

$$\tilde{\mathrm S}\ge\frac{3\pi}{2|\mathfrak w|}\Bigl[\Bigl(1-\bigl(|\mathfrak w|C_{\rm Diag}+2+\tfrac3{|\mathfrak w|}\bigr)\frac1{z^{\theta_k/2}}\Bigr)\mathrm L^N_{k+1}(\alpha,z)-\tfrac43\,z^{\theta_{k+1}}\Bigr].$$

This is Lemma A.4 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 28; see Sources). Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). In the proof, $\mathrm L^N(x,z)=\mathrm L(x/N^2,z)=\log(1+N^2/x)+z$ is the function $\mathrm L_k^N$ of the parameter page without the exponent $\theta_k$.

## Depends on

- [Replacement of the 2D stochastic Burgers diagonal sum by an integral](sum-to-integral-replacement-for-the-2d-burgers-diagonal-sum.md)
- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- By the sum-to-integral replacement, $|\tilde{\mathrm S}-\mathrm I|\le C_{\rm Diag}$, so it suffices to bound $\mathrm I$.
- The classical integrals used are $\int_0^\infty\frac{dr}{\beta+\gamma r^2}=\frac{\pi}{2\sqrt{\beta\gamma}}$ and $\int_0^\pi\frac{d\theta}{\beta+\gamma\cos^2\theta}=\frac{\pi}{\sqrt{\beta(\beta+\gamma)}}$ for $\beta,\gamma>0$ (the source's Lemma A.1, which it proves only by saying that it is a change of variables in standard integrals); the second follows from the substitution $t=\tan\theta$ on $(0,\pi/2)$, which turns it into twice $\int_0^\infty dt/(\beta t^2+\beta+\gamma)$.
- For $k\ge4$, where $\theta_k\in[\frac12,\frac34]$, the change of variables $u=\mathrm L^N(N^2(r+\alpha_N),z)=\log(1+\frac1{r+\alpha_N})+z$, $du=-dr/((r+\alpha_N)(r+\alpha_N+1))$ turns $\mathrm I$ into

    $$\int_0^\pi\int_{\mathrm L^N(N^2(1+\alpha_N),z)}^{\mathrm L^N(\alpha,z)}\frac{du\,d\theta}{1+|\mathfrak w|^2(\cos\theta)^2u^{\theta_k}},$$

    and the second classical integral with $\beta=1$, $\gamma=|\mathfrak w|^2u^{\theta_k}$ gives $\mathrm I=\frac\pi{|\mathfrak w|}(\mathrm I_1-\mathrm I_2)$ with $\mathrm I_1=\int u^{-\theta_k/2}du$ and $\mathrm I_2=\int\bigl(u^{-\theta_k/2}-(|\mathfrak w|^{-2}+u^{\theta_k})^{-1/2}\bigr)du$, both over the same range.
- The first integral is explicit, because $\theta_{k+1}=1-\theta_k/2$; this is where the powers $\theta_k\to\frac23$ come from:

    $$\mathrm I_1=\bigl[\mathrm L^N(\alpha,z)^{\theta_{k+1}}-\mathrm L^N(N^2(1+\alpha_N),z)^{\theta_{k+1}}\bigr]/\theta_{k+1}.$$

    The second is an error term,

    $$\mathrm I_2\le\bigl[\mathrm L^N(\alpha,z)^{1-\theta_k}-\mathrm L^N(N^2(1+\alpha_N),z)^{1-\theta_k}\bigr]/(|\mathfrak w|(1-\theta_k)),$$

    of lower order than $\mathrm I_1$ since $\theta_{k+1}-(1-\theta_k)=\theta_k/2>0$.
- For even $k$, $\tilde{\mathrm S}\le\frac\pi{|\mathfrak w|}(\mathrm I_1-\mathrm I_2)+C_{\rm Diag}$ and dropping the negative terms, with $\theta_{k+1}\in[\frac23,1)$ and $\mathrm L^N_{k+1}\ge z^{\theta_{k+1}}$, gives the first bound. For odd $k$, $\tilde{\mathrm S}\ge\frac\pi{|\mathfrak w|}(\mathrm I_1-\mathrm I_2)-C_{\rm Diag}$, and the subtracted terms are estimated with $1+\alpha_N\le2$, so that

    $$\mathrm L^N(N^2(1+\alpha_N),z)^{\theta_{k+1}}\le(\log2+z)^{\theta_{k+1}}\le(\log2)^{\theta_{k+1}}+z^{\theta_{k+1}},$$

    and with $\theta_{k+1}\ge\theta_k/2$.
- For $k=3$ the integral $\mathrm I$ has an explicit primitive after the angular integration and the substitution $v=1+|\mathfrak w|^2u$, and for $k=2$ one has $\mathrm L_2^N\equiv1$ because $\theta_2=0$, so that the angular integral and the integral in $r$ are done directly.

## Expansion

Break the proof down: state the change of variables and the angular integration, the one-variable integrals $\mathrm I_1$ and $\mathrm I_2$ with their primitives, the upper bound for even $k$ and the lower bound for odd $k$ with the exact error terms $|\mathfrak w|C_{\rm Diag}/z^{\theta_{k+1}}$ and $\frac43z^{\theta_{k+1}}$, and the small values of $k$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: Appendix A, Lemmas A.1 and A.4 and the proof of Lemma A.4, pp. 22 and 28–31. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
