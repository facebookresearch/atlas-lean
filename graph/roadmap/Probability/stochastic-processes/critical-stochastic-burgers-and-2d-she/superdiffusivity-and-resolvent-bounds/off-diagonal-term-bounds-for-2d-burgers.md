# Bounds on the off-diagonal terms of the 2D stochastic Burgers quadratic form

This is the statement that the following holds in the notation of the [decomposition page](diagonal-and-off-diagonal-decomposition-for-2d-burgers.md). Let $\mathcal Z_1$ and $\mathcal Z_2$ be positive operators on $\Gamma L^2$, diagonal both in chaos and in Fourier, with Fourier multipliers $\zeta^{(1)}$ and $\zeta^{(2)}$.

1. If for every $n$ and $k_{1:n}\in(\mathbb Z^2)^n$ one has $\sum_{\ell+m=k_1}\frac{|k_2|}{|m|}\,\mathbb J^N_{\ell,m}\,\zeta^{(1)}_{n+1}(\ell,m,k_{2:n})\le\zeta^{(2)}_n(k_{1:n})$, then for every $\varphi\in\Gamma L^2_n$

$$\bigl\langle(\mathcal A_+^N)^*\mathcal Z_1\mathcal A_+^N\varphi,\varphi\bigr\rangle_{\rm off_1}\le\frac{2|\mathfrak w|^2(n-1)}{\pi^2}\langle(-\mathcal L_0)\mathcal Z_2\varphi,\varphi\rangle.$$

2. If for every $n$ and $k_{1:n}$ one has $\sum_{\ell+m=k_1}\frac{\mathbb J^N_{\ell,m}\,\zeta^{(1)}_{n+1}(\ell,m,k_{2:n})}{|\ell||m|}\le\frac{\zeta^{(2)}_n(k_{1:n})}{|k_1|\,|k_{1:n}|}$, where $|k_{1:n}|=\bigl(\sum_i|k_i|^2\bigr)^{1/2}$, then

$$\bigl\langle(\mathcal A_+^N)^*\mathcal Z_1\mathcal A_+^N\varphi,\varphi\bigr\rangle_{\rm off_2}\le\frac{|\mathfrak w|^2(n-1)(n-2)}{\pi^2}\langle(-\mathcal L_0)\mathcal Z_2\varphi,\varphi\rangle.$$

The notation, including how the source's Laplace variable $\lambda$ and vector $\mathfrak w$ correspond to the folder's $\mu$ and $\lambda\mathfrak w$, is that of the [parameter page](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md). This is Lemma 4.9 of G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked, whose proof follows ideas of Cannizzaro, Erhard and Toninelli, Comm. Pure Appl. Math. 76 (2023).

## Depends on

- [Diagonal and off-diagonal decomposition of the 2D stochastic Burgers quadratic form](diagonal-and-off-diagonal-decomposition-for-2d-burgers.md)
- [Parameters, operators and comparison operators of the 2D stochastic Burgers iteration](parameters-and-comparison-operators-of-the-2d-burgers-iteration.md)

## Proof depends on

- Put $\Phi(k_{1:n})=\prod_{i=1}^n|k_i|\,|\hat\varphi(k_{1:n})|$. For the first type, the Cauchy–Schwarz inequality and $ab\le a^2/2+b^2/2$, applied to the two factors of the off-diagonal sum with weights built from $\Phi$, and the symmetry of the two resulting terms give a bound by $c_{\rm off_1}(n)\sum_{k_{1:n+1}}\frac{\Phi(k_1+k_2,k_3,k_{4:n+1})^2}{|k_2||k_3|\prod_{i\ge4}|k_i|^2}\mathbb J^N_{k_1,k_2}\zeta^{(1)}_{n+1}(k_{1:n+1})$, where $c_{\rm off_1}(n)=|\mathfrak w|^2\,n!\,n(n-1)/\pi^2$.
- After the change of variables $k_{1:n+1}\mapsto(\ell,m,k_{2:n})$ and the hypothesis, this is at most $c_{\rm off_1}(n)\sum_{k_{1:n}}|\hat\varphi(k_{1:n})|^2|k_1|^2\zeta^{(2)}_n(k_{1:n})$; by the symmetry of $\hat\varphi$ and $\zeta^{(2)}_n$ one has $n!\sum_{k_{1:n}}|k_1|^2|\hat\varphi|^2\zeta^{(2)}_n=\frac2n\langle(-\mathcal L_0)\mathcal Z_2\varphi,\varphi\rangle$, which gives the constant $2|\mathfrak w|^2(n-1)/\pi^2$.
- For the second type the same steps with the constant $c_{\rm off_2}(n)=|\mathfrak w|^2\,n!\,n(n-1)(n-2)/(4\pi^2)$ and the hypothesis with $1/(|\ell||m|)$ give $c_{\rm off_2}(n)\sum_{k_{1:n}}|\hat\varphi(k_{1:n})|^2|k_1||k_2||k_3|\,\zeta^{(2)}_n(k_{1:n})/|k_{1:n}|$; then $|k_3|\le|k_{1:n}|$ and, by the symmetry of $\hat\varphi$ and $\zeta^{(2)}_n$, the product $|k_1||k_2|$ is replaced by its average over pairs, which is at most $\frac2n\sum_i|k_i|^2$, and this gives the constant $|\mathfrak w|^2(n-1)(n-2)/\pi^2$.

## Expansion

Break the proof down: state the Cauchy–Schwarz step for each type separately, with the weights, the resulting sum, the change of variables and the symmetrization, and track the constants $c_{\rm off_1}$ and $c_{\rm off_2}$ to the stated prefactors.

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://doi.org/10.1214/24-EJP1249), Electron. J. Probab. 29 (2024), 1–34, read in [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), whose numbering is used; the published numbering and text were not checked: §4, Lemma 4.9 and its proof, pp. 12–13.
