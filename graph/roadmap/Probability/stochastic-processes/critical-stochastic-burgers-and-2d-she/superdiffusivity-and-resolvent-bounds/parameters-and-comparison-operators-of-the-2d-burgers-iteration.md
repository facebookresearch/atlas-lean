# Parameters and comparison operators of the 2D stochastic Burgers iteration

This page fixes the notation of the iterative estimates for the resolvent of the regularized 2D conservative stochastic Burgers equation in the strong coupling regime, as used in the sources of the pages that depend on it. The source's Laplace variable $\lambda$ is the $\mu$ of the [Green–Kubo resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md) page, and its vector $\mathfrak w$ is the product $\lambda\mathfrak w$ of the coupling and the drift vector of the [regularized stochastic Burgers equation](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md) page; the source has no separate coupling, so each of its constants depends on $|\mathfrak w|$ only. It writes the noise as $\nabla\cdot\xi$ for a vector white noise where the folder writes $(-\Delta)^{1/2}\xi$ for a scalar one (derived: both have Fourier covariance $|k|^2$), works on the torus of side $2\pi$ with the Fourier cut-off at $N$ where the folder's torus has side $2\pi N$ and cut-off $1$ (its (1.4)–(1.6)), and writes $\mathcal L_0$, $\mathcal A_\pm^N$ for the folder's $\mathcal L_0$, $\mathcal A_\pm$ and $\mathcal N$ for the number operator.

Let $\delta\in(0,1)$ and let $N$, $n$, $k$ be natural numbers.

- The *skew Laplacian* $\mathcal L_0^{\mathfrak w}$ acts on the $n$-th chaos by $\widehat{\mathcal L_0^{\mathfrak w}\varphi}(k_{1:n})=-\tfrac12(\mathfrak w\cdot k)^2_{1:n}\,\hat\varphi(k_{1:n})$, with $(\mathfrak w\cdot k)^2_{1:n}=\sum_{i=1}^n(\mathfrak w\cdot k_i)^2$, next to the [Fock-space operator](fock-space-generator-decomposition.md) $\mathcal L_0$ with multiplier $-\tfrac12|k_{1:n}|^2$.
- The exponents $\theta_k$ are given by $\theta_2=0$ and $\theta_{k+1}=1-\theta_k/2$, that is $\theta_k=\tfrac23\bigl(1-(-\tfrac12)^{k-2}\bigr)$ for $k\ge2$. The source prints the recursion for $k\ge3$; the closed form gives $\theta_3=1$ and so also the step from $k=2$.
- For $x>0$ and $z>1$, $\mathrm L(x,z)=\log(1+x^{-1})+z$, $\mathrm L_k(x,z)=\mathrm L(x,z)^{\theta_k}$ and $\mathrm L_k^N(x,z)=\mathrm L_k(x/N^2,z)$.
- The error coefficients are $z_k(n)=K(n+k)^{9/2+3\delta/2}$ and $f_k(n)=3\,z_k(n)^{2/3}$, where $K$ is a large constant depending on $|\mathfrak w|$ (the source remarks that a lower bound of the form $a(|\mathfrak w|\vee|\mathfrak w|^{-1})^b$ suffices); they satisfy $z_k(n+1)=z_{k+1}(n)$ and $f_k(n+1)=f_{k+1}(n)$.
- The *diagonal comparison operators* are, with $\mathcal N$ the number operator and $\lambda>0$ the Laplace variable, $\mathcal S_k^N=f_k(\mathcal N)\,\mathrm L_k^N(\lambda-\mathcal L_0,z_k(\mathcal N))$ for odd $k\ge3$, and $\mathcal S_k^N=f_k(\mathcal N)^{-1}\bigl[\mathrm L_k^N(\lambda-\mathcal L_0,z_k(\mathcal N))-f_k(\mathcal N)\bigr]$ for even $k\ge2$.
- The constants are $c_2=1/(\pi(|\mathfrak w|^2\vee1))$ and, for $k\ge1$, $c_{2k+1}=\dfrac{3}{2\pi|\mathfrak w|}\,\dfrac{1+\frac1{2k^{1+\delta}}}{c_{2k}}$ and $c_{2k+2}=\dfrac{3}{2\pi|\mathfrak w|}\,\dfrac{1-\frac1{2k^{1+\delta}}}{\bigl(1+\frac1{2k^{1+\delta}}\bigr)c_{2k+1}}$, with $c_{2k+1}>1$ and $c_{2k+2}<1$; the source remarks that they are checked by induction on odd and even indices separately, in the cases $|\mathfrak w|>1$ and $|\mathfrak w|<1$, and that $c_{2k+1}$ and $c_{2k+2}$ converge to positive finite limits, larger and smaller than $1$, because $\sum_k 1/(2k^{1+\delta})$ converges.
- For self-adjoint operators on the Fock space, $A\le B$ means $\langle A\varphi,\varphi\rangle\le\langle B\varphi,\varphi\rangle$ for every $\varphi$ in every chaos.

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, [*$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*](https://arxiv.org/abs/2404.07728v2), arXiv:2404.07728v2 (2 December 2024; a preprint): §4, (4.1)–(4.6), Definition 4.2, and the constants of Theorem 4.5 with Remark 4.6, pp. 9–10 (version of 2 December 2024).
