# Landau–Ginzburg functional and Ornstein–Zernike correlation length

Adding a gradient stiffness $\frac{c}{2}|\nabla\phi|^2$ to the Landau potential produces the Landau–Ginzburg functional, whose Gaussian approximation gives the Ornstein–Zernike propagator $\hat{G}(k) = (c k^2 + a t)^{-1}$ with $\nu = 1/2$ and $\eta = 0$.

Let $d \ge 1$ and fix positive constants $c > 0$, $a > 0$, and $u > 0$. For a slowly varying real scalar order-parameter field $\phi : \mathbb{R}^d \to \mathbb{R}$ (with $\phi \in H^1(\mathbb{R}^d) \cap L^4(\mathbb{R}^d)$ on a large box or $\mathbb{R}^d$) and external field $h : \mathbb{R}^d \to \mathbb{R}$, the *Landau–Ginzburg free-energy functional* is

$$
\mathcal{F}[\phi] = \int_{\mathbb{R}^d} \Big(\frac{c}{2} |\nabla \phi(x)|^2 + \frac{1}{2}\, a t\, \phi(x)^2 + \frac{u}{4}\, \phi(x)^4 - h(x)\, \phi(x)\Big)\, d^d x.
$$

In the *Gaussian (quadratic) approximation* ($u = 0$ for $t > 0$, or expanding $\phi = m^* + \delta\phi$ to quadratic order for $t < 0$ with $m^* = \sqrt{-at/u}$), the two-point correlation function $G(x - y) = \langle \delta\phi(x)\, \delta\phi(y) \rangle$ (in units $\beta = 1$) solves the screened Poisson equation $(-c \Delta + m_{\mathrm{eff}}^2) G(x) = \delta(x)$, where $m_{\mathrm{eff}}^2 = a t$ for $t > 0$ and $m_{\mathrm{eff}}^2 = 2 a (-t)$ for $t < 0$.

**Theorem (Ornstein–Zernike correlation structure).** For every $t \neq 0$, defining the correlation length $\xi(t) = \sqrt{c} / m_{\mathrm{eff}} > 0$:

1. The Fourier-space susceptibility (propagator) is

$$
\hat{G}(k) = \frac{1}{c |k|^2 + m_{\mathrm{eff}}^2} = \frac{c^{-1}}{|k|^2 + \xi(t)^{-2}}
\qquad (k \in \mathbb{R}^d),
$$

giving mean-field correlation-length exponent $\nu = 1/2$ ($\xi(t) \propto |t|^{-1/2}$) and critical anomalous dimension $\eta = 0$ ($\hat{G}(k) \propto |k|^{-2}$ at $t = 0$).

2. In $d \ge 3$ at $t > 0$, the real-space propagator decays as $G(x) \sim C_d |x|^{-(d-2)}$ for $|x| \ll \xi(t)$ and exponentially as $G(x) \sim C_d' |x|^{-(d-1)/2} \xi^{-(d-3)/2} e^{-|x|/\xi(t)}$ for $|x| \gg \xi(t)$.

## Depends on

- [Landau free-energy functional and classical mean-field exponents](landau-free-energy-and-mean-field-exponents.md): uniform Landau free-energy density and mean-field minimum $m^*$

## Proof depends on

- [Landau free-energy functional and classical mean-field exponents](landau-free-energy-and-mean-field-exponents.md): quadratic expansion of $f_L$ around $m = 0$ ($t > 0$) and $m^*$ ($t < 0$)

## Sources

- N. Goldenfeld, *Lectures on Phase Transitions and the Renormalization Group*, Addison-Wesley, 1992, Chapter 6, §§6.1–6.4, [doi:10.1201/9780429493492](https://doi.org/10.1201/9780429493492).
- M. Kardar, *Statistical Physics of Fields*, Cambridge University Press, 2007, Chapter 3, §§3.1–3.3, [doi:10.1017/CBO9780511815881](https://doi.org/10.1017/CBO9780511815881).
