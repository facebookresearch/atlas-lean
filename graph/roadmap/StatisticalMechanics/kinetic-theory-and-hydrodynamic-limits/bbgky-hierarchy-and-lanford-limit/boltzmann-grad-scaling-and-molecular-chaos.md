# Boltzmann–Grad scaling limit and propagation of chaos

The Boltzmann–Grad low-density limit sends $N \to \infty$ and sphere diameter $\varepsilon \to 0$ with $N \varepsilon^{d-1} \to \alpha > 0$, keeping the mean free path finite while the excluded volume fraction $N \varepsilon^d \to 0$.

Let $d \ge 2$. Consider a sequence of $N$-particle hard-sphere systems with sphere diameters $\varepsilon_N > 0$ and symmetric initial probability densities $f_{0,N}$ on $\mathcal{D}_N^{\varepsilon_N}$.

1. **Boltzmann–Grad scaling.** The sequence $(N, \varepsilon_N)$ obeys the *Boltzmann–Grad scaling* with inverse mean-free-path parameter $\alpha > 0$ (commonly normalized to $\alpha = 1$) if

$$
N \to \infty,
\qquad
\varepsilon_N \to 0,
\qquad
N\, \varepsilon_N^{d-1} \to \alpha \in (0, \infty).
$$

In this scaling, the total volume fraction occupied by spheres vanishes ($N \varepsilon_N^d \sim \alpha \varepsilon_N \to 0$, dilute gas), while the prefactor $(N - s) \varepsilon_N^{d-1}$ in the BBGKY hierarchy converges to $\alpha$ for every fixed $s \ge 1$, giving an $O(1)$ collision rate per particle per unit time.

2. **Molecular chaos (Kac's chaoticity) and propagation of chaos.** A sequence of symmetric probability laws $(f_N)_{N \ge 1}$ is *$f$-chaotic* (satisfies *molecular chaos* with respect to a one-particle probability density $f$ on $\mathbb{R}^d \times \mathbb{R}^d$) if for every fixed integer $s \ge 1$, the $s$-particle marginal $f_N^{(s)}$ converges weakly, as probability measures (against every bounded continuous test function on $(\mathbb{R}^d \times \mathbb{R}^d)^s$), to the $s$-fold tensor product $f^{\otimes s}$:

$$
f_N^{(s)} \longrightarrow f^{\otimes s} \qquad \text{as } N \to \infty.
$$

*Propagation of chaos* on a time interval $[0, t_{\max}]$ means that if the initial data $(f_{0,N})$ are $f_0$-chaotic, then for every $t \in [0, t_{\max}]$ the time-evolved marginals $(f_N^{(s)}(t))$ remain $f(t)$-chaotic, where $f(t)$ solves the inhomogeneous hard-sphere Boltzmann equation $\partial_t f + v \cdot \nabla_x f = \alpha\, Q_{\mathrm{HS}}(f, f)$ with the hard-sphere collision operator in the $\omega$-representation of Gallagher, Saint-Raymond and Texier,

$$
Q_{\mathrm{HS}}(f, f)(v) = \int_{\mathbb{R}^d} \int_{\mathbb{S}^{d-1}} \bigl(f(v')\, f(v_*') - f(v)\, f(v_*)\bigr)\, \bigl(\omega \cdot (v_* - v)\bigr)_+\, d\omega\, dv_*,
$$

with post-collisional velocities $v' = v + \omega \cdot (v_* - v)\, \omega$ and $v_*' = v_* - \omega \cdot (v_* - v)\, \omega$ (the dependence on $(t, x)$ suppressed).

## Depends on

- [BBGKY hierarchy for hard-sphere marginals](bbgky-hierarchy-for-hard-spheres.md): BBGKY scaling factor $(N - s)\varepsilon^{d-1}$
- [Spatially inhomogeneous Boltzmann equation and hydrodynamic moments](../boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md): limiting spatially inhomogeneous Boltzmann equation

## Proof depends on

- [BBGKY hierarchy for hard-sphere marginals](bbgky-hierarchy-for-hard-spheres.md): formal limit of the BBGKY hierarchy into the Boltzmann hierarchy

## Sources

- H. Grad, "Principles of the kinetic theory of gases", in *Handbuch der Physik*, Vol. XII, Springer, 1958, pp. 205–294, [doi:10.1007/978-3-642-45892-7_3](https://doi.org/10.1007/978-3-642-45892-7_3).
- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Chapter 1, [doi:10.4171/129](https://doi.org/10.4171/129).
