# Jost solutions and scattering data for 1D Schrödinger operators

For a real Faddeev-class potential $u$ with $\int_{\mathbb{R}} (1+|x|)|u(x)|\,dx < \infty$, the 1D Schrödinger equation $-y'' + uy = k^2 y$ admits canonical Jost solutions determining transmission, reflection, and bound-state norming data.

Let $u : \mathbb{R} \to \mathbb{R}$ belong to the **Faddeev class** $L^1_1(\mathbb{R})$, meaning $u$ is measurable and $\int_{-\infty}^{\infty} (1 + |x|)|u(x)|\,dx < \infty$. Consider the stationary one-dimensional Schrödinger eigenvalue equation

$$
-y''(x) + u(x) y(x) = k^2 y(x), \qquad x \in \mathbb{R},\; \operatorname{Im} k \ge 0.
$$

1. **Jost solutions:** For every $k \in \overline{\mathbb{C}_+} = \{\operatorname{Im} k \ge 0\}$, there exist unique solutions $f_+(x, k)$ and $f_-(x, k)$ (analytic in $\operatorname{Im} k > 0$ and continuous up to $\operatorname{Im} k = 0$) satisfying the asymptotic boundary conditions

$$
\lim_{x \to +\infty} e^{-ikx} f_+(x, k) = 1, \qquad \lim_{x \to -\infty} e^{ikx} f_-(x, k) = 1,
$$

constructed by solving Volterra integral equations with kernel $k^{-1}\sin(k(y - x))$.
2. **Transmission and reflection coefficients:** For every real $k \in \mathbb{R} \setminus \{0\}$, the pair $\{f_+(x, k), f_+(x, -k)\}$ is a fundamental basis of solutions with Wronskian $W(f_+(\cdot, k), f_+(\cdot, -k)) = -2ik$, yielding unique scattering amplitudes $a(k), b(k)$ such that $f_-(x, k) = a(k) f_+(x, -k) + b(k) f_+(x, k)$. The **transmission coefficient** $t(k) = 1/a(k)$ and **right reflection coefficient** $r_+(k) = b(k)/a(k)$ satisfy the unitarity relation

$$
|t(k)|^2 + |r_+(k)|^2 = 1 \qquad (k \in \mathbb{R} \setminus \{0\}),
$$

together with the reality symmetry $r_+(-k) = \overline{r_+(k)}$.
3. **Discrete spectrum and norming constants:** The self-adjoint operator $L = -\partial_x^2 + u$ on $L^2(\mathbb{R})$ has at most finitely many simple negative eigenvalues $E_j = -\kappa_j^2 < 0$ ($\kappa_1 > \dots > \kappa_N > 0$), occurring precisely at the simple zeros $k = i\kappa_j$ of $a(k)$ in the upper half-plane, where $f_+(x, i\kappa_j) \in L^2(\mathbb{R})$ has positive **right norming constant** $c_j = \|f_+(\cdot, i\kappa_j)\|_{L^2}^{-2} > 0$. The tuple $\mathcal{S}(u) = (r_+(k);\, \{\kappa_j, c_j\}_{j=1}^N)$ is the **right scattering data** of $u$.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../Analysis/operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

None.

## Sources

- P. Deift and E. Trubowitz, "Inverse scattering on the line", *Communications on Pure and Applied Mathematics* 32 (1979), 121–251. https://doi.org/10.1002/cpa.3160320202, §2, Theorems 1–2 (Jost solutions, Volterra integral equations, and scattering data in $L^1_1(\mathbb{R})$).
- M. J. Ablowitz and H. Segur, *Solitons and the Inverse Scattering Transform*, SIAM Studies in Applied Mathematics 4, SIAM, 1981. https://doi.org/10.1137/1.9781611970883, Chapter 1, §1.2 (direct scattering problem for the 1D Schrödinger operator).
