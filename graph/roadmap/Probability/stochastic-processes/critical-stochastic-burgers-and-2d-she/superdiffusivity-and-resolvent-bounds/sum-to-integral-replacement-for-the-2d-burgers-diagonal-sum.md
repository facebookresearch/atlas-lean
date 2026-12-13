# Replacement of the 2D stochastic Burgers diagonal sum by an integral

In the notation of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md), write $\mathbb Z^2_0=\mathbb Z^2\setminus\{0\}$ for the nonzero wave-vectors (the source's (A.1) uses the symbol without defining it; the Fourier modes of mean-zero kernels are nonzero, its Remark 2.3). For $\lambda>0$, $z>1$, $N\in\mathbb N$, an integer $k\ge2$, $n\in\mathbb N$, wave-vectors $k_{1:n}\in(\mathbb Z^2_0)^n$ and $\mathfrak w\in\mathbb R^2$, put $\alpha=\lambda+|k_{1:n}|^2$, $\alpha_N=\alpha/N^2$ and, for $\ell,m\in\mathbb Z^2_0$ with $\ell+m=k_1$,

$$\tilde\Gamma=\tfrac12\bigl(|\ell|^2+|m|^2+|k_{2:n}|^2\bigr),\qquad\tilde\Gamma^{\mathfrak w}=\tfrac12\bigl((\mathfrak w\cdot\ell)^2+(\mathfrak w\cdot m)^2+(\mathfrak w\cdot k)^2_{2:n}\bigr),$$

$$\tilde{\mathrm S}=\sum_{\ell+m=k_1}\frac{\mathbb J^N_{\ell,m}}{\lambda+\tilde\Gamma+\tilde\Gamma^{\mathfrak w}\,\mathrm L_k^N(\lambda+\tilde\Gamma,z)},$$

$$\mathrm I=\int_0^\pi\!\!\int_0^1\frac{dr\,d\theta}{(r+\alpha_N)(r+\alpha_N+1)\bigl(1+|\mathfrak w|^2(\cos\theta)^2\mathrm L_k^N(N^2(r+\alpha_N),z)\bigr)}.$$

Then there is a constant $C_{\rm Diag}$, independent of $\lambda$, $z$, $k_{1:n}$, $N$, $k$ and $\mathfrak w$, with $|\tilde{\mathrm S}-\mathrm I|\le C_{\rm Diag}$. This is Lemma A.2 of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2), p. 23; see Sources); the source remarks that its proof of Theorem 4.5 would work if the constant depended on $|\mathfrak w|$, and that independence comes at no significant extra cost. Notation and conventions, including the source's Laplace variable $\lambda$ and vector $\mathfrak w$ against the folder's $\mu$ and $\lambda\mathfrak w$, are those of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md).

## Depends on

- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- The proof modifies $\tilde{\mathrm S}$ in six steps $\mathrm S_0=\tilde{\mathrm S},\dots,\mathrm S_6=\mathrm I$, each at the price of an absolute additive constant $C_i$ independent of all the variables above.
- Step 1 replaces the condition $|k_1|\le N$ in $\mathbb J^N_{\ell,m}$ by $|k_1|\le N/2$; the lost summands have $|\ell|\ge N/4$ or $|m|\ge N/4$, and their total is bounded by $\sum_{N/4\le|\ell|\le N}|\ell|^{-2}$, an absolute constant.
- Step 2 replaces $\tilde\Gamma,\tilde\Gamma^{\mathfrak w}$ by $\Gamma=|\ell|^2+\frac12|k_{1:n}|^2$ and $\Gamma^{\mathfrak w}=(\mathfrak w\cdot\ell)^2+\frac12(\mathfrak w\cdot k)^2_{1:n}$, using $\tilde\Gamma=\Gamma-\ell\cdot k_1$, $\tilde\Gamma^{\mathfrak w}=\Gamma^{\mathfrak w}-(\mathfrak w\cdot k_1)(\mathfrak w\cdot\ell)$ and $\frac12\le\Gamma\lesssim\tilde\Gamma\lesssim\Gamma$; the three resulting error sums are bounded by absolute constants, the first as $\sum_{|\ell|\le N}|\ell\cdot k_1|/(\tilde\Gamma\Gamma)\lesssim1$ by splitting into $|\ell|\ge|k_1|$ and $|\ell|<|k_1|$, the second by the mean value theorem for $\mathrm L_k^N$, the third by passing to an integral in polar coordinates.
- Step 3 replaces $\Gamma^{\mathfrak w}$ by $(\mathfrak w\cdot\ell)^2$, dropping the part $\frac12(\mathfrak w\cdot k)^2_{1:n}$, and bounds the error by an integral in polar coordinates evaluated with the second integral of the source's Lemma A.1; step 4 removes the constraint $|m|\le N$, the added terms having $|\ell|\ge N/2$ and being bounded as in step 1.
- Step 5 replaces the sum by the integral

    $$\mathrm S_5=\int_{\mathbb R^2}\mathbb 1_{\{|x|\le1\}}\bigl[\alpha_N+|x|^2+(\mathfrak w\cdot x)^2\mathrm L_k^N(N^2(\alpha_N+|x|^2),z)\bigr]^{-1}dx,$$

    writing each summand as an integral over a cell of side $1/N$ and applying the mean value theorem on each cell to the integrand, whose gradient has three explicit terms; the summands with $|\ell\cdot\mathfrak w|\le|\mathfrak w|$ are treated separately, since the integrand changes rapidly there. Step 6 passes to polar coordinates, uses the $\pi$-periodicity in the angle, and bounds the difference of the integrands by the two summands $(r+\alpha_N)^2(\dots)$ and $\alpha_N|\mathfrak w|^2(\cos\theta)^2\mathrm L_k^N$ of its numerator, which integrate to at most absolute constants.

## Expansion

Break the proof down: state each of the six replacements as a separate estimate, with its additive constant, in particular the lattice-sum-to-integral step and the comparison of the two integrands after the change to polar coordinates.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: Appendix A, (A.1)–(A.4), Lemma A.2, Remark A.3 and the proof, pp. 22–28. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
