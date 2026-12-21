# Solvability of the periodic Poisson cell problem on the torus

A uniformly elliptic periodic diffusion generator $\mathcal{L}_0$ on $\mathbb{T}^n$ solves the cell equation $-\mathcal{L}_0 \chi = h$ if and only if $h$ has zero mean under the unique invariant measure $\mu$ of $\mathcal{L}_0$.

Let $n \ge 1$, let $g \in C^\infty(\mathbb{T}^n, \mathbb{R}^n)$, and let $a \in C^\infty(\mathbb{T}^n, \mathbb{R}^{n \times n}_{\mathrm{sym}})$ be uniformly elliptic: there exist constants $0 < \lambda \le \Lambda < \infty$ such that $\lambda |\xi|^2 \le \xi^\top a(y) \xi \le \Lambda |\xi|^2$ for all $y \in \mathbb{T}^n$ and $\xi \in \mathbb{R}^n$. Consider the periodic second-order elliptic operator

$$
(\mathcal{L}_0 \varphi)(y) = g(y) \cdot \nabla_y \varphi(y) + \frac{1}{2} a(y) : \nabla_y^2 \varphi(y), \qquad y \in \mathbb{T}^n.
$$

**Theorem (Periodic cell problem and Fredholm alternative).** By the strong maximum principle on the compact torus $\mathbb{T}^n$, the kernel of $\mathcal{L}_0$ in $H^1(\mathbb{T}^n)$ consists solely of constant functions, and by the Fredholm alternative together with elliptic regularity the adjoint equation $\mathcal{L}_0^* \rho = 0$ on $\mathbb{T}^n$ admits a unique smooth strictly positive probability density $\rho \in C^\infty(\mathbb{T}^n)$ with $\int_{\mathbb{T}^n} \rho(y)\,dy = 1$, defining the invariant measure $\mu(dy) = \rho(y)\,dy$. For any $h \in C^\infty(\mathbb{T}^n)$, the periodic Poisson cell equation

$$
-\mathcal{L}_0 \chi = h \qquad \text{on } \mathbb{T}^n
$$

admits a solution $\chi \in C^\infty(\mathbb{T}^n)$ if and only if the **centering condition**

$$
\int_{\mathbb{T}^n} h(y)\, \mu(dy) = 0
$$

holds. Under this condition, the solution $\chi$ is unique up to an additive constant, and fixing $\int_{\mathbb{T}^n} \chi(y)\,\mu(dy) = 0$ selects the unique mean-zero periodic corrector $\chi \in C^\infty(\mathbb{T}^n)$.

## Depends on

- [Fast–slow multiscale diffusion system](fast-slow-diffusion-system.md)
- [Fredholm alternative, Riesz–Schauder form](../../../../Analysis/operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Maximum principle on `ℝⁿ` for subsolutions bounded above with bounded drift](../../../stochastic-calculus/fokker-planck-equation/le-zero-of-backward-kolmogorov.md)

## Proof depends on

- [Fast–slow multiscale diffusion system](fast-slow-diffusion-system.md)
- [Fredholm alternative, Riesz–Schauder form](../../../../Analysis/operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Maximum principle on `ℝⁿ` for subsolutions bounded above with bounded drift](../../../stochastic-calculus/fokker-planck-equation/le-zero-of-backward-kolmogorov.md)
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md)

## Sources

- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*, AMS Chelsea Publishing (2011), Chapter 3, Section 3.3, Theorem 3.3.1, [AMS](https://doi.org/10.1090/chel/374).
- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 7, Sections 7.2.2–7.2.3 and Chapter 11, Section 11.2, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
