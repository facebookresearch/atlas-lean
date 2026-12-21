# Strong duality and Schrödinger system for entropic optimal transport

Entropic optimal transport satisfies strong convex duality with an unconstrained smooth concave dual objective whose optimality conditions are the coupled nonlinear Schrödinger (Sinkhorn) fixed-point equations.

**Theorem (Di Marino–Gerolin, 2020; Peyré–Cuturi, 2019).** Let $X$ and $Y$ be Polish spaces with Borel probability measures $\mu \in \mathcal{P}(X)$ and $\nu \in \mathcal{P}(Y)$, let $c : X \times Y \to [0, \infty)$ be bounded and continuous (more generally, bounded and Borel measurable), and let $\varepsilon > 0$.

1. **Strong duality:**

$$
\mathrm{OT}_\varepsilon(\mu, \nu) = \sup_{f \in L^\infty(\mu),\, g \in L^\infty(\nu)} \left\{ \int_X f\, d\mu + \int_Y g\, d\nu - \varepsilon \iint_{X \times Y} \left(\exp\!\left(\frac{f(x) + g(y) - c(x, y)}{\varepsilon}\right) - 1\right) d\mu(x)\, d\nu(y) \right\},
$$

and the supremum is attained precisely by the bounded Schrödinger potentials $(f_\varepsilon, g_\varepsilon) \in L^\infty(\mu) \times L^\infty(\nu)$ of the unique optimal coupling $\pi_\varepsilon$.
2. **Schrödinger (Sinkhorn) system:** A pair $(f, g) \in L^\infty(\mu) \times L^\infty(\nu)$ attains the dual supremum if and only if it solves the coupled soft-min system

$$
f(x) = -\varepsilon \log \int_Y \exp\!\left(\frac{g(y) - c(x, y)}{\varepsilon}\right) d\nu(y) \quad (\mu\text{-a.e.}),
$$

$$
g(y) = -\varepsilon \log \int_X \exp\!\left(\frac{f(x) - c(x, y)}{\varepsilon}\right) d\mu(x) \quad (\nu\text{-a.e.}).
$$

**Proof.** For any $\pi \in \Pi(\mu, \nu)$ and any $(f, g) \in L^\infty(\mu) \times L^\infty(\nu)$, applying the elementary inequality $u v \le u \log u - u + e^v$ (Fenchel–Young for $x \log x - x$) pointwise with $u = \frac{d\pi}{d(\mu \otimes \nu)}$ and $v = \frac{f(x) + g(y) - c(x, y)}{\varepsilon}$ and integrating against $\mu \otimes \nu$ establishes weak duality (dual $\le$ primal), with equality if and only if $\frac{d\pi}{d(\mu \otimes \nu)} = \exp((f + g - c)/\varepsilon)$ $(\mu \otimes \nu)$-a.e. (Di Marino–Gerolin 2020, Lemma 2.10). By the existence of bounded maximizing potentials $(f_\varepsilon, g_\varepsilon) \in L^\infty(\mu) \times L^\infty(\nu)$ and the equivalence of dual attainment, the $(c, \varepsilon)$-transform fixed-point equations, and marginal feasibility of $\exp((f + g - c)/\varepsilon)(\mu \otimes \nu)$ (Di Marino–Gerolin 2020, Theorem 2.8, Proposition 2.11, and Proposition 2.12), both strong duality (1) and the Schrödinger system characterization (2) follow.

## Depends on

- [Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport](entropic-ot-existence-uniqueness-gibbs-kernel.md)

## Proof depends on

- [Existence, uniqueness, and Gibbs-kernel form of entropic optimal transport](entropic-ot-existence-uniqueness-gibbs-kernel.md)
- [Donsker–Varadhan variational formula for relative entropy](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/kl-div-eq-i-sup.md)

## Sources

- S. Di Marino and A. Gerolin, [*An optimal transport approach for the Schrödinger bridge problem and convergence of Sinkhorn algorithm*](https://doi.org/10.1007/s10915-020-01325-7), J. Sci. Comput. 85(2) (2020), Article 27: Lemma 2.10, Proposition 2.11, and Proposition 2.12.
- G. Peyré and M. Cuturi, [*Computational Optimal Transport*](https://doi.org/10.1561/2200000073), Found. Trends Mach. Learn. 11(5–6) (2019), 355–607: Section 4.4, Proposition 4.4 (finite discrete case).
- C. Léonard, [*A survey of the Schrödinger problem and some of its connections with optimal transport*](https://doi.org/10.3934/dcds.2014.34.1533), Discrete Contin. Dyn. Syst. 34(4) (2014), 1533–1574: Section 2.
