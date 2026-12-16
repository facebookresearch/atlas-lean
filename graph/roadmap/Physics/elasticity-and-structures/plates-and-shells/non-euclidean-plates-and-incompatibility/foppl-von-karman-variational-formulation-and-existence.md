# Variational formulation and existence of clamped incompatible Föppl–von Kármán equilibria

For a clamped bounded planar plate with square-integrable target Gaussian curvature $K_{\bar a}$ and transverse load $q$, the incompatible Föppl–von Kármán system arises as the Euler–Lagrange equations of a coercive, weakly lower semicontinuous functional on $H^2_0(\omega)$ that admits at least one global minimizer.

**Theorem.** Let $\omega \subset \mathbb{R}^2$ be a bounded simply connected open domain with $C^{1,1}$ boundary, let $h > 0$, $Y > 0$, $\nu \in (-1, 1/2)$, and $D = Y h^3/(12(1-\nu^2)) > 0$. Given $K_{\bar a} \in L^2(\omega)$ and $q \in L^2(\omega)$, for each $w \in H^2_0(\omega)$ let $\Phi(w) \in H^2_0(\omega)$ be the unique weak solution of the clamped biharmonic compatibility equation

$$
\frac{1}{Y} \Delta^2 \Phi(w) = -\frac{1}{2}[w, w] + K_{\bar a} \quad \text{in } \omega.
$$

Then the reduced incompatible Föppl–von Kármán energy functional

$$
\mathcal{J}[w] = \frac{D}{2} \int_\omega \bigl[(\Delta w)^2 - 2(1 - \nu)\det D^2 w\bigr]\, dx + \frac{h}{2 Y} \int_\omega \bigl(\Delta \Phi(w)\bigr)^2\, dx - \int_\omega q w\, dx
$$

is coercive and weakly sequentially lower semicontinuous on $H^2_0(\omega)$, attains its global minimum at some $w_* \in H^2_0(\omega)$, and $(w_*, \Phi(w_*))$ is a weak solution of the incompatible Föppl–von Kármán equations.

## Depends on

- [Incompatible Föppl–von Kármán equations with target Gaussian curvature](incompatible-foppl-von-karman-equations.md)
- [Existence and uniqueness of weak solutions in linear elastostatics](../../linear-elastostatics/existence-and-uniqueness-of-weak-solutions-in-linear-elastostatics.md)

## Proof depends on

- [Incompatible Föppl–von Kármán equations with target Gaussian curvature](incompatible-foppl-von-karman-equations.md)
- [Existence and uniqueness of weak solutions in linear elastostatics](../../linear-elastostatics/existence-and-uniqueness-of-weak-solutions-in-linear-elastostatics.md)

## Expansion

Break this frontier variational existence result into self-contained sub-results:

1. **Biharmonic Airy solver:** Weak existence, uniqueness, and continuous dependence of $\Phi(w) \in H^2_0(\omega)$ for the clamped biharmonic equation with right-hand side $-\frac{1}{2}[w, w] + K_{\bar a} \in H^{-2}(\omega)$, using compactness of $H^2(\omega) \hookrightarrow W^{1,4}(\omega)$ to control $[w, w]$.
2. **Weak continuity of the Monge–Ampère bracket:** Prove that $w_k \rightharpoonup w$ in $H^2_0(\omega)$ implies $[w_k, w_k] \to [w, w]$ strongly in $H^{-2}(\omega)$, hence $\Phi(w_k) \to \Phi(w)$ strongly in $H^2_0(\omega)$.
3. **Coercivity and direct method:** Establish coercivity of $\mathcal{J}$ on $H^2_0(\omega)$ via Poincaré's inequality for $\Delta$ and apply the direct method of the calculus of variations to obtain a minimizer and derive its Euler–Lagrange equation.

## Sources

- P. G. Ciarlet, *Mathematical Elasticity, Volume II: Theory of Plates* (North-Holland, 1997), Chapter 5, Theorem 5.8-3, [ISBN 978-0-444-82570-4](https://www.sciencedirect.com/bookseries/studies-in-mathematics-and-its-applications/vol/27/suppl/C).
- M. Lewicka, L. Mahadevan, and M. R. Pakzad, "The Föppl–von Kármán equations for plates with incompatible strains", *Proceedings of the Royal Society A* 467 (2011), 402–426, Section 5, [doi:10.1098/rspa.2010.0138](https://doi.org/10.1098/rspa.2010.0138).
