# Bound on the diagonal term of the 2D stochastic Burgers quadratic form

This is the statement that the following holds in the notation of the [decomposition page](diagonal-and-off-diagonal-decomposition-for-2d-burgers.md). Let $\mathcal Z_1$ and $\mathcal Z_2$ be positive operators on $\Gamma L^2$, diagonal both in chaos and in Fourier, with Fourier multipliers $\zeta^{(1)}=(\zeta^{(1)}_n)_n$ and $\zeta^{(2)}=(\zeta^{(2)}_n)_n$. Suppose that for every $n$ and every $k_{1:n}\in(\mathbb Z^2)^n$

$$\sum_{\ell+m=k_1}\mathbb J^N_{\ell,m}\,\zeta^{(1)}_{n+1}(\ell,m,k_{2:n})\le\zeta^{(2)}_n(k_{1:n}).$$

Then, with the scalar product of $\Gamma L^2_n$ being $n!$ times the $L^2$ product as on the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md), for every $\varphi\in\Gamma L^2_n$

$$\bigl\langle(\mathcal A_+^N)^*\mathcal Z_1\mathcal A_+^N\varphi,\varphi\bigr\rangle_{\rm Diag}\le\frac1{\pi^2}\,\langle(-\mathcal L_0^{\mathfrak w})\mathcal Z_2\varphi,\varphi\rangle,$$

and the same holds with all inequalities reversed. The notation, including how the source's Laplace variable $\lambda$ and vector $\mathfrak w$ correspond to the folder's $\mu$ and $\lambda\mathfrak w$, is that of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). This is Lemma 4.8 of G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked; the corresponding lemma for the AKPZ equation is Lemma 3.7 of Cannizzaro, Erhard and Toninelli, Comm. Pure Appl. Math. 76 (2023).

## Depends on

- [Diagonal and off-diagonal decomposition of the 2D stochastic Burgers quadratic form](diagonal-and-off-diagonal-decomposition-for-2d-burgers.md)
- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- By the formula for the diagonal term, it equals $\frac{n!\,n}{2\pi^2}\sum_{k_{1:n}}(\mathfrak w\cdot k_1)^2|\hat\varphi(k_{1:n})|^2\sum_{\ell+m=k_1}\mathbb J^N_{\ell,m}\zeta^{(1)}_{n+1}(\ell,m,k_{2:n})$, the sum over $k_{1:n}$ being real and nonnegative.
- The hypothesis bounds the inner sum by $\zeta^{(2)}_n(k_{1:n})$, so the diagonal term is at most $\frac{n!\,n}{2\pi^2}\sum_{k_{1:n}}(\mathfrak w\cdot k_1)^2|\hat\varphi(k_{1:n})|^2\zeta^{(2)}_n(k_{1:n})$; if the inequality in the hypothesis is reversed, the inequality is reversed here.
- Since $\hat\varphi$ and $\zeta^{(2)}_n$ are symmetric in $k_{1:n}$ (the multiplier $\zeta^{(2)}_n$ of the diagonal-in-Fourier operator $\mathcal Z_2$ acts on symmetric kernels, so it is symmetric), the weight $n(\mathfrak w\cdot k_1)^2$ can be replaced by $(\mathfrak w\cdot k)^2_{1:n}=-2\times$ the multiplier of $\mathcal L_0^{\mathfrak w}$, which turns the bound into $\frac{n!}{\pi^2}\sum_{k_{1:n}}(-\mathcal L_0^{\mathfrak w})|\hat\varphi(k_{1:n})|^2\zeta^{(2)}_n(k_{1:n})$, and this is $\pi^{-2}\langle(-\mathcal L_0^{\mathfrak w})\mathcal Z_2\varphi,\varphi\rangle$ by the definition of the scalar product of $\Gamma L^2_n$.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked: §4, Lemma 4.8 and its proof, p. 11.
