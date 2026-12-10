# Larkin random-force model and the Larkin length

Linearizing a quenched pinning potential to a displacement-independent random force $f(x)$ yields an exactly solvable Gaussian field whose roughness grows as scale $L^{4-d}$ for $d < 4$, identifying the Larkin length $L_c$ where nonlinear pinning and metastability set in.

Let $d \ge 1$, $\kappa > 0$, and let $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^d$ be the discrete $d$-dimensional torus of side length $L \ge 2$ with zero-mode fixed ($\sum_{x \in \Lambda_L} u(x) = 0$). Replace the nonlinear potential $V(x, u)$ by its first-order Taylor expansion $V(x, u) \approx V(x, 0) - f(x)\, u(x)$, where $(f(x))_{x \in \Lambda_L}$ are independent centered random forces with variance $\Delta_0 := \Delta(0) = \mathbb{E}[f(x)^2] > 0$:

$$
\mathcal{H}_{\Lambda_L}^{\mathrm{Larkin}}(u) = \frac{\kappa}{2} \sum_{\{x, y\}} \bigl(u(x) - u(y)\bigr)^2 - \sum_{x \in \Lambda_L} f(x)\, u(x).
$$

**Theorem (Larkin, 1970).** On $\Lambda_L$ with zero mean constraint:

1. (Exact minimizer and disorder variance.) The unique zero-temperature minimizer $u^*$ solves $-\kappa (\Delta_{\Lambda_L} u^*)(x) = f(x) - \bar{f}$ (where $\bar{f} = L^{-d} \sum_y f(y)$), and its displacement variance between sites $x, 0 \in \Lambda_L$ is given in Fourier modes $q \in (\frac{2\pi}{L}\mathbb{Z}^d \cap (-\pi, \pi]^d) \setminus \{0\}$ with $\lambda(q) = 2 \sum_{j=1}^d (1 - \cos q_j)$ by

$$
\mathbb{E}\bigl[\bigl(u^*(x) - u^*(0)\bigr)^2\bigr] = \frac{2 \Delta_0}{\kappa^2 L^d} \sum_{q \neq 0} \frac{1 - \cos(q \cdot x)}{\lambda(q)^2}.
$$

2. (Dimensional scaling and upper critical dimension $d_c = 4$.) Near $q = 0$, $(1 - \cos(q \cdot x)) / \lambda(q)^2 \asymp \|x\|_2^2 / \|q\|_2^2$, which is integrable at $q = 0$ if and only if $d > 2$:
   - for $d = 3$, the $L \to \infty$ limit exists and grows linearly with Larkin roughness exponent $\zeta_{\mathrm{Larkin}} = (4 - d)/2 = 1/2$: there exist constants $0 < c_3 \le C_3 < \infty$ such that

$$
c_3\, \frac{\Delta_0}{\kappa^2}\, \|x\|_2 \le \lim_{L \to \infty} \mathbb{E}\bigl[\bigl(u^*(x) - u^*(0)\bigr)^2\bigr] \le C_3\, \frac{\Delta_0}{\kappa^2}\, \|x\|_2;
$$

   - for $d \in \{1, 2\}$, the periodic $L \to \infty$ limit diverges in the infrared (as $L$ in $d = 1$ and $\log L$ in $d = 2$ for fixed $x \neq 0$); instead, on a finite box of size $L$ with Dirichlet boundary (or evaluating the periodic sum at $\|x\|_2 \asymp L$), the displacement variance grows with Larkin exponent $\zeta_{\mathrm{Larkin}} = (4 - d)/2$:

$$
c_d\, \frac{\Delta_0}{\kappa^2}\, L^{4 - d} \le \mathbb{E}\bigl[\bigl(u^*(x) - u^*(0)\bigr)^2\bigr] \le C_d\, \frac{\Delta_0}{\kappa^2}\, L^{4 - d} \qquad (\|x\|_2 \asymp L,\ d \in \{1, 2\});
$$

   - for $d = 4$, the $L \to \infty$ limit exists and grows logarithmically as $\Theta\bigl((\Delta_0 / \kappa^2) \log \|x\|_2\bigr)$;
   - for $d > 4$, $\int_{[-\pi, \pi]^d} \lambda(q)^{-2}\, dq < \infty$, so $\sup_x \lim_{L \to \infty} \mathbb{E}[(u^*(x) - u^*(0))^2] < \infty$ and the interface remains flat at all scales.

3. (Larkin length.) For a nonlinear potential with force correlation range $r_f > 0$ in dimension $d < 4$, the scale at which the scale-$L$ Larkin displacement reaches $r_f$ defines the *Larkin length*

$$
L_c := \left(\frac{\kappa^2 r_f^2}{\Delta_0}\right)^{\!1/(4 - d)}.
$$

On length scales $L \ll L_c$, the random force is well approximated by a single-valued convex problem with a unique ground state; on scales $L \gg L_c$, nonlinear pinning generates exponentially many metastable states and invalidates perturbation theory.

## Depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): discrete harmonic elastic Hamiltonian on a box $\Lambda$
- [Random-bond and random-field disorder correlators](random-bond-and-random-field-correlators.md): force correlator amplitude $\Delta_0 = \Delta(0)$ and correlation range $r_f$

## Proof depends on

- [Disordered elastic manifold Hamiltonian](disordered-elastic-manifold-hamiltonian.md): Euler–Lagrange equation $-\kappa \Delta u^* = f$

## Sources

- A. I. Larkin, "Effect of inhomogeneities on the structure of the mixed state of superconductors", *Soviet Physics JETP* 31 (1970), 784–786.
- T. Giamarchi, "Disordered Elastic Media", in *Encyclopedia of Complexity and Systems Science*, Springer, 2009, pp. 2019–2038, §3.1, [doi:10.1007/978-0-387-30440-3_127](https://doi.org/10.1007/978-0-387-30440-3_127).
- K. J. Wiese, "Theory and experiments for disordered elastic manifolds, depinning, avalanches, and sandpiles", *Reports on Progress in Physics* 85 (2022), 086502, §2.3, [doi:10.1088/1361-6633/ac4648](https://doi.org/10.1088/1361-6633/ac4648).
