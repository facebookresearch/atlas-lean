# Centering condition and diffusive homogenization scaling

In diffusive homogenization ($\alpha = 2$), an $O(\varepsilon^{-1})$ oscillatory drift averages to zero under the fast invariant measure, shifting nontrivial macroscopic dynamics onto the $O(1)$ diffusive time scale.

Let $(X^\varepsilon_t, Y^\varepsilon_t) \in \mathbb{R}^m \times \mathbb{T}^n$ solve the diffusive-scale fast–slow system ($\alpha = 2$) with smooth, bounded, $1$-periodic-in-$y$ coefficients and cross-covariation matrix $\mathbb{E}[dW_t\, dV_t^\top] = R\,dt$:

$$
\begin{aligned}
dX^\varepsilon_t &= \left(\frac{1}{\varepsilon} f_0(X^\varepsilon_t, Y^\varepsilon_t) + f_1(X^\varepsilon_t, Y^\varepsilon_t)\right) dt + \sigma(X^\varepsilon_t, Y^\varepsilon_t)\, dW_t, \\
dY^\varepsilon_t &= \left(\frac{1}{\varepsilon^2} g_0(X^\varepsilon_t, Y^\varepsilon_t) + \frac{1}{\varepsilon} g_1(X^\varepsilon_t, Y^\varepsilon_t)\right) dt + \frac{1}{\varepsilon} \tau(X^\varepsilon_t, Y^\varepsilon_t)\, dV_t,
\end{aligned}
$$

which specializes to the single-process periodic-environment diffusion $dX^\varepsilon_t = \varepsilon^{-1} b(X^\varepsilon_t/\varepsilon)\,dt + \sigma(X^\varepsilon_t/\varepsilon)\,dW_t$ on $\mathbb{R}^d$ upon setting $m = n = d$, $Y^\varepsilon_t = X^\varepsilon_t/\varepsilon \bmod \mathbb{Z}^d$, $V_t = W_t$, $R = I_d$, $\tau = \sigma$, $f_0 = g_0 = b$, and $f_1 = g_1 = 0$. Assuming $\tau\tau^\top$ is uniformly elliptic with unique invariant measure $\mu_x(dy)$ for the frozen fast generator $\mathcal{L}_0^x = g_0 \cdot \nabla_y + \frac{1}{2}(\tau\tau^\top) : \nabla_y^2$, the system satisfies the **centering condition** if

$$
\int_{\mathbb{T}^n} f_0(x, y)\, \mu_x(dy) = 0 \qquad \text{for every } x \in \mathbb{R}^m.
$$

Its joint infinitesimal generator decomposes by powers of $\varepsilon$ as $\mathcal{L}^\varepsilon = \varepsilon^{-2} \mathcal{L}_0 + \varepsilon^{-1} \mathcal{L}_1 + \mathcal{L}_2$, where

$$
\begin{aligned}
\mathcal{L}_1 &= f_0 \cdot \nabla_x + g_1 \cdot \nabla_y + (\sigma R \tau^\top) : \nabla_x \nabla_y, \\
\mathcal{L}_2 &= f_1 \cdot \nabla_x + \frac{1}{2}(\sigma \sigma^\top) : \nabla_x^2,
\end{aligned}
$$

with $(\sigma R \tau^\top) : \nabla_x \nabla_y \varphi := \sum_{j=1}^m \sum_{k=1}^n (\sigma R \tau^\top)_{jk} \partial_{x_j} \partial_{y_k} \varphi$. Under the centering condition, the vector-valued periodic cell problem $-\mathcal{L}_0^x \chi(x, \cdot) = f_0(x, \cdot)$ on $\mathbb{T}^n$ admits a unique mean-zero smooth periodic solution $\chi : \mathbb{R}^m \times \mathbb{T}^n \to \mathbb{R}^m$.

## Depends on

- [Fast–slow multiscale diffusion system](fast-slow-diffusion-system.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)

## Proof depends on

- [Fast–slow multiscale diffusion system](fast-slow-diffusion-system.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 11, Sections 11.1–11.3, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*, AMS Chelsea Publishing (2011), Chapter 3, Section 3.4, [AMS](https://doi.org/10.1090/chel/374).
