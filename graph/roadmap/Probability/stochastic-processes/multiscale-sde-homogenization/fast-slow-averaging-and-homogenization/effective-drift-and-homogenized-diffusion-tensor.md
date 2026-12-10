# Effective drift and homogenized diffusion tensor

Given a centered diffusive-scale fast–slow system with cell-problem corrector $\chi$, the macroscopic limit diffusion is determined by an effective drift vector $\bar{b}(x)$ and a symmetric positive-semidefinite homogenized diffusion tensor $D_{\mathrm{eff}}(x)$.

Let $(X^\varepsilon_t, Y^\varepsilon_t)$ satisfy the centered diffusive-scale multiscale system with frozen invariant measure $\mu_x(dy)$ on $\mathbb{T}^n$, operators $\mathcal{L}_0, \mathcal{L}_1, \mathcal{L}_2$, and unique mean-zero periodic corrector $\chi : \mathbb{R}^m \times \mathbb{T}^n \to \mathbb{R}^m$ solving $-\mathcal{L}_0^x \chi(x, y) = f_0(x, y)$. Orient the Jacobian matrices row-wise by $(\nabla_x \chi)_{ij} := \partial_{x_j} \chi_i \in \mathbb{R}^{m \times m}$ and $(\nabla_y \chi)_{ik} := \partial_{y_k} \chi_i \in \mathbb{R}^{m \times n}$, and denote the componentwise mixed-derivative contraction by $\bigl((\sigma R \tau^\top) : \nabla_x \nabla_y \chi\bigr)_i := \sum_{j=1}^m \sum_{k=1}^n (\sigma R \tau^\top)_{jk}\, \partial_{x_j}\partial_{y_k}\chi_i$.

The **effective drift** $\bar{b} : \mathbb{R}^m \to \mathbb{R}^m$ and the **homogenized diffusion tensor** $D_{\mathrm{eff}} : \mathbb{R}^m \to \mathbb{R}^{m \times m}_{\mathrm{sym}}$ (defined so the limiting generator is $\bar{\mathcal{L}} = \bar{b} \cdot \nabla_x + D_{\mathrm{eff}} : \nabla_x^2$) are given by

$$
\bar{b}(x) := \int_{\mathbb{T}^n} \Bigl(f_1(x, y) + (\nabla_x \chi)(x, y)\, f_0(x, y) + (\nabla_y \chi)(x, y)\, g_1(x, y) + (\sigma R \tau^\top)(x, y) : \nabla_x \nabla_y \chi(x, y)\Bigr)\, \mu_x(dy)
$$

and

$$
D_{\mathrm{eff}}(x) := \frac{1}{2} \int_{\mathbb{T}^n} \Bigl(\sigma\sigma^\top + (\nabla_y \chi)\, \tau R^\top \sigma^\top + \sigma R \tau^\top (\nabla_y \chi)^\top + (\nabla_y \chi)\, (\tau \tau^\top)\, (\nabla_y \chi)^\top\Bigr)(x, y)\, \mu_x(dy).
$$

In the single-process periodic-environment specialization $dX^\varepsilon_t = \varepsilon^{-1} b(X^\varepsilon_t / \varepsilon)\,dt + \sigma(X^\varepsilon_t / \varepsilon)\,dW_t$ on $\mathbb{R}^d$ (with $Y^\varepsilon_t = X^\varepsilon_t/\varepsilon \bmod \mathbb{Z}^d$, $f_1 = 0$, $g_1 = 0$, $\tau = \sigma$, $R = I_d$, and $\chi$ independent of $x$), $\bar{b} = 0$ and the homogenized tensor simplifies to the symmetric positive-semidefinite quadratic form

$$
D_{\mathrm{eff}} = \frac{1}{2} \int_{\mathbb{T}^d} \bigl(I_d + \nabla_y \chi(y)\bigr)\, (\sigma \sigma^\top)(y)\, \bigl(I_d + \nabla_y \chi(y)\bigr)^\top\, \mu(dy).
$$

## Depends on

- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)
- [Centering condition and diffusive homogenization scaling](centering-condition-and-diffusive-scaling.md)

## Proof depends on

- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)
- [Centering condition and diffusive homogenization scaling](centering-condition-and-diffusive-scaling.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 11, Sections 11.2–11.4 and Chapter 13, Section 13.3, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*, AMS Chelsea Publishing (2011), Chapter 3, Section 3.4, [AMS](https://doi.org/10.1090/chel/374).
