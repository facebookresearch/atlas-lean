# Parameters, operators and comparison operators of the 2D stochastic Burgers iteration

This page fixes the notation for the iterative estimates of the resolvent of the regularized 2D conservative stochastic Burgers equation in the strong coupling regime, used by the pages that depend on it: the Fock-space operators of the rescaled equation, the second-chaos vector, the recursion operators, the exponents, comparison functions and constants of the iteration, and the order of operators. All of it is that of De Gaspari and Haunschmid-Sibitz ([arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2); see Sources).

### Operators and conventions

- On $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$ the Fourier basis is $e_k(x)=e^{\iota k\cdot x}/(2\pi)$, $k\in\mathbb Z^2$, with $\iota=\sqrt{-1}$, and $\hat\varphi(k)=\int\varphi\,\overline{e_k}$. The Fock space $\Gamma L^2=\bigoplus_n\Gamma L^2_n$, with $\Gamma L^2_n$ the symmetric functions on $(\mathbb T^2)^n$ that have mean zero in every variable, carries the scalar product $\langle f,g\rangle=\sum_n n!\,\langle f_n,g_n\rangle_{L^2((\mathbb T^2)^n)}$; it is identified with $L^2$ of the white noise through the Wiener–Itô chaos decomposition (the source's §2.2). The Wiener chaos of degree $n$ and the space $\Gamma L^2_n$ are identified, and $\Gamma L^2_n$ is written for both.
- With $\mathbb J^N_{\ell,m}=\mathbb 1_{\{0<|\ell|\le N,\;0<|m|\le N,\;0<|\ell+m|\le N\}}$ (the source's (2.3)), the generator is $\mathcal L^N=\mathcal L_0+\mathcal A_+^N+\mathcal A_-^N$ with $(\mathcal A_+^N)^*=-\mathcal A_-^N$ (its Lemma 2.4), where, on the $n$-th chaos (its (2.2)),

    $$\widehat{\mathcal L_0\varphi}(k_{1:n})=-\tfrac12|k_{1:n}|^2\,\hat\varphi(k_{1:n}),$$

    $$\widehat{\mathcal A_+^N\varphi}(k_{1:n+1})=-\frac{\iota}{\pi(n+1)}\sum_{1\le i<j\le n+1}\mathbb J^N_{k_i,k_j}\,[\mathfrak w\cdot(k_i+k_j)]\,\hat\varphi\bigl(k_i+k_j,k_{\{1:n+1\}\setminus\{i,j\}}\bigr),$$

    $$\widehat{\mathcal A_-^N\varphi}(k_{1:n-1})=-\frac{\iota n}{\pi}\sum_{j=1}^{n-1}(\mathfrak w\cdot k_j)\sum_{\ell+m=k_j}\mathbb J^N_{\ell,m}\,\hat\varphi\bigl(\ell,m,k_{\{1:n-1\}\setminus\{j\}}\bigr).$$

    The source notes that its $\mathcal A_-^N$ differs by a sign from the one printed in Cannizzaro, Gubinelli and Toninelli, which it attributes to a typo there.
- The second-chaos vector is $\mathfrak n^N=I^{-1}\tilde{\mathcal N}^N$, where $I$ is the isometry of the Wiener–Itô decomposition and, for the white noise $\eta$ (the source's (3.1)),

    $$\tilde{\mathcal N}^N[\eta]=\frac1{2\pi}\int_{\mathbb T^2}\Pi_N{:}(\Pi_N\eta)^2{:}(x)\,dx=\sum_{\substack{\ell+m=0\\0<|\ell|\le N}}{:}\hat\eta(\ell)\hat\eta(m){:}\,;$$

    equivalently $\widehat{\mathfrak n^N}(j_1,j_2)=\mathbb 1_{\{0<|j_1|\le N,\;j_1+j_2=0\}}$ (its (3.2)).
- The recursion operators (the source's Definition 3.3) are, for the resolvent parameter $\lambda>0$, $\mathcal H_2^N=0$ and, for $k\ge3$,

    $$\mathcal H_k^N=(\mathcal A_+^N)^*\bigl(\lambda-\mathcal L_0+\mathcal H_{k-1}^N\bigr)^{-1}\mathcal A_+^N.$$

    They are written $\mathcal H_k$ when $N$ is clear; the symbol $\mathcal H$ is not used for a chaos on these pages.

### Parameters

Let $\delta\in(0,1)$ and let $N$, $n$, $k$ be natural numbers.

- The *skew Laplacian* $\mathcal L_0^{\mathfrak w}$ acts on the $n$-th chaos by

    $$\widehat{\mathcal L_0^{\mathfrak w}\varphi}(k_{1:n})=-\tfrac12(\mathfrak w\cdot k)^2_{1:n}\,\hat\varphi(k_{1:n}),\qquad(\mathfrak w\cdot k)^2_{1:n}=\sum_{i=1}^n(\mathfrak w\cdot k_i)^2,$$

    next to the [Fock-space operator](fock-space-generator-decomposition.md) $\mathcal L_0$ with multiplier $-\tfrac12|k_{1:n}|^2$.
- The exponents $\theta_k$ are given by $\theta_2=0$ and $\theta_{k+1}=1-\theta_k/2$, that is $\theta_k=\tfrac23\bigl(1-(-\tfrac12)^{k-2}\bigr)$ for $k\ge2$. The source prints the recursion for $k\ge3$; the closed form gives $\theta_3=1$ and so also the step from $k=2$.
- For $x>0$ and $z>1$, $\mathrm L(x,z)=\log(1+x^{-1})+z$, $\mathrm L_k(x,z)=\mathrm L(x,z)^{\theta_k}$ and $\mathrm L_k^N(x,z)=\mathrm L_k(x/N^2,z)$.
- The error coefficients are $z_k(n)=K(n+k)^{9/2+3\delta/2}$ and $f_k(n)=3\,z_k(n)^{2/3}$, where $K$ is a large constant depending on $|\mathfrak w|$ (the source remarks that a lower bound of the form $a(|\mathfrak w|\vee|\mathfrak w|^{-1})^b$ suffices); they satisfy $z_k(n+1)=z_{k+1}(n)$ and $f_k(n+1)=f_{k+1}(n)$.
- The *diagonal comparison operators* are, with $\mathcal N$ the number operator and $\lambda>0$ the resolvent parameter (the source's Laplace variable),

    $$\mathcal S_k^N=f_k(\mathcal N)\,\mathrm L_k^N(\lambda-\mathcal L_0,z_k(\mathcal N))\quad(k\ge3\text{ odd}),$$

    $$\mathcal S_k^N=f_k(\mathcal N)^{-1}\bigl[\mathrm L_k^N(\lambda-\mathcal L_0,z_k(\mathcal N))-f_k(\mathcal N)\bigr]\quad(k\ge2\text{ even}).$$

- The constants are $c_2=1/(\pi(|\mathfrak w|^2\vee1))$ and, for $k\ge1$,

    $$c_{2k+1}=\frac{3}{2\pi|\mathfrak w|}\,\frac{1+\frac1{2k^{1+\delta}}}{c_{2k}},\qquad c_{2k+2}=\frac{3}{2\pi|\mathfrak w|}\,\frac{1-\frac1{2k^{1+\delta}}}{\bigl(1+\frac1{2k^{1+\delta}}\bigr)c_{2k+1}}.$$

- For self-adjoint operators $A$, $B$ on the Fock space, $A\le B$ means $\langle A\varphi,\varphi\rangle\le\langle B\varphi,\varphi\rangle$ for every $\varphi$ in every chaos (the source's Definition 4.3).

### Relation to the folder's objects

The source's Laplace variable $\lambda$ is the $\mu$ of the [Green–Kubo resolvent identity](bulk-diffusivity-and-green-kubo-resolvent-representation.md) page, and its vector $\mathfrak w$ is the product $\lambda\mathfrak w$ of the coupling and the drift vector of the [regularized stochastic Burgers equation](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md) page; the source has no separate coupling, so each of its constants depends on $|\mathfrak w|$ only. It writes the noise as $\nabla\cdot\xi$ for a vector white noise where the folder writes $(-\Delta)^{1/2}\xi$ for a scalar one (derived: both have Fourier covariance $|k|^2$). It works with the rescaled solution $\eta^N(t,x)=N\eta(N^2t,Nx)$ on the torus $\mathbb T^2$ of side $2\pi$ (its (1.4)–(1.5)), on which the Fourier cut-off sits at $N$, where the folder's torus has side $2\pi N$ and cut-off $1$. The operators $\mathcal L_0$, $\mathcal A_\pm^N$ above are the Fock-space decomposition of the [Fock-space page](fock-space-generator-decomposition.md), written there for the chaoses $\mathcal H_n$, with the source's exact Fourier kernels for the rescaled equation; the generator $\mathcal L^N$ is $N^2$ times the generator written in the folder's variables, so the Laplace variable of the bulk diffusivity appears as $\lambda N^2$ in the resolvent $(\lambda N^2-\mathcal L^N)^{-1}$ (derived from its Proposition 3.1; its (1.6) rescales the Green–Kubo integral in the same way).

## Depends on

- [Wiener–Itô Fock-space decomposition of the 2D Burgers and AKPZ generators](fock-space-generator-decomposition.md)
- [Ultraviolet-regularized critical 2D stochastic Burgers and anisotropic KPZ equations](critical-2d-stochastic-burgers-and-anisotropic-kpz-equations.md)

## Sources

- G. De Gaspari and L. A. Haunschmid-Sibitz, *$(\log t)^{2/3}$-superdiffusivity for the 2d stochastic Burgers equation*, [arXiv:2404.07728v2](https://arxiv.org/abs/2404.07728v2) (2 December 2024), the open copy read, whose numbering and page numbers are used here: §2.2–2.3 (Lemma 2.4, (2.1)–(2.3)), §3 ((3.1)–(3.2), Definition 3.3), §4 ((4.1)–(4.6), Definitions 4.2 and 4.3, and the constants of Theorem 4.5 with Remark 4.1), pp. 5–10. It is published as Electron. J. Probab. 29 (2024), 1–34, [doi:10.1214/24-EJP1249](https://doi.org/10.1214/24-EJP1249); the published text was not opened, so its numbering and text were not checked.
