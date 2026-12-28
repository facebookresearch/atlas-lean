# Renormalized approximations of the KPZ equation converge to the Cole–Hopf solution

Let $\mathbb{T}$ be the one-dimensional torus, the interval $[0, 2\pi]$ with periodic boundary conditions, and $\xi$ space-time white noise on $\mathbb{R} \times
\mathbb{T}$. Let $\varrho$ be a smooth compactly supported function on $\mathbb{R}^2$ with $\int \varrho = 1$, put
$\delta_\varepsilon(t, x) = \varepsilon^{-3} \varrho(\varepsilon^{-2} t, \varepsilon^{-1} x)$ and $\xi_\varepsilon = \delta_\varepsilon * \xi$. Fix $\beta > 0$ and an initial
condition $h_0 \in \mathcal{C}^\beta(\mathbb{T})$, and let $h_\varepsilon$ solve

$$\partial_t h_\varepsilon = \partial_x^2 h_\varepsilon + (\partial_x h_\varepsilon)^2 + \xi_\varepsilon - C_\varepsilon, \qquad h_\varepsilon(0) = h_0.$$

**Theorem (Hairer).** There is a diverging choice of constants $C_\varepsilon$ such that $h_\varepsilon$ converges in probability to a limiting process $h$. The constants
can be chosen so that $h$ does not depend on $\varrho$ and coincides with the Hopf–Cole solution: $h = \log Z$, where $Z$ is the solution of the Itô equation
$dZ = \partial_x^2 Z \, dt + Z \, dW$ with $Z(0) = e^{h_0}$, for an $L^2$-cylindrical Wiener process $W$ whose derivative is $\xi$.

The constants $C_\varepsilon$ depend on $\varrho$. The coefficients here are $1$ in front of $\partial_x^2 h$ and of $(\partial_x h)^2$; the
[Cole–Hopf page](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md) uses $\frac12$ for both, which a linear change of the time and
space variables relates to the form here.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the KPZ regularity structure, generated from $\Xi$ of homogeneity $-\frac32^-$ by the abstract integration map $\mathcal{I}$ and $\mathcal{I}' = \partial \mathcal{I}$, and
  its local subcriticality (Friz–Hairer, Section 15.2);
- the renormalization group of the structure and the renormalized equations it produces, in which the counterterms reduce to one constant
  (Friz–Hairer, Sections 15.3 and 15.5);
- the convergence of the renormalized models and its independence of the mollifier (Friz–Hairer, Section 15.5.3);
- the identification of the limit with the Hopf–Cole solution, through the same renormalized approximations of $Z = e^h$.

## Depends on

- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Gaussian model convergence and the BCCH renormalized SPDE theorem](bphz-convergence-and-renormalized-spde-equation.md)
- [Local subcriticality and abstract fixed-point theorem in regularity structures](local-subcriticality-and-abstract-fixed-point-theorem.md)
- [Hairer's Reconstruction Theorem](hairer-reconstruction-theorem.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Sources

- P. K. Friz and M. Hairer, *A Course on Rough Paths: With an Introduction to Regularity Structures*, 2nd ed., Springer (2020), [Springer](https://doi.org/10.1007/978-3-030-41556-3), read in the authors' copy at <https://www.hairersoft.com/hairer/notes/RoughPaths.pdf>: Section 15.1, the Itô equation (15.2), Theorem 15.2 and Remarks 15.3 and 15.4, pp. 289–292; Section 15.5.3, p. 314, for the
  independence of the limiting model from the mollifier.
- M. Hairer, *Solving the KPZ equation*, Annals of Mathematics 178 (2013), 559–664, which Friz–Hairer cite for the theorem (not read; unverified).
