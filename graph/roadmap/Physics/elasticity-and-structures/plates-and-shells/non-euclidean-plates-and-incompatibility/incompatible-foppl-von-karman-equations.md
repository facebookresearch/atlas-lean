# Incompatible Föppl–von Kármán equations with target Gaussian curvature

For a thin non-Euclidean isotropic plate with weakly incompatible target metric $\bar a = I_2 + 2\bar{\boldsymbol{\varepsilon}}$, the linearized Gauss compatibility equation introduces the target Gaussian curvature $K_{\bar a}$ as a source term in the Airy biharmonic equation.

**Theorem.** Let $\omega \subset \mathbb{R}^2$ be a simply connected open domain, let $h > 0$, $Y > 0$, $\nu \in (-1, 1/2)$, and $D = Y h^3 / (12(1 - \nu^2)) > 0$. Consider a thin isotropic plate with target first fundamental form $\bar a_{\alpha\beta} = \delta_{\alpha\beta} + 2\bar\varepsilon_{\alpha\beta}$ ($\bar{\boldsymbol{\varepsilon}} \in C^2(\omega; \operatorname{Sym}_2(\mathbb{R}))$), linearized target Gaussian curvature

$$
K_{\bar a} = -\operatorname{curl}\operatorname{curl}(\bar{\boldsymbol{\varepsilon}}) = -\partial_y^2 \bar\varepsilon_{xx} - \partial_x^2 \bar\varepsilon_{yy} + 2\partial_x \partial_y \bar\varepsilon_{xy},
$$

and vanishing target curvature tensor $\bar b = 0$. Let $u_1, u_2 \in C^3(\omega)$ and $w \in C^4(\omega)$ define the von Kármán in-plane strain

$$
\varepsilon_{\alpha\beta} = \frac{1}{2}\bigl(\partial_\alpha u_\beta + \partial_\beta u_\alpha + \partial_\alpha w\, \partial_\beta w\bigr) - \bar\varepsilon_{\alpha\beta},
$$

linked to the divergence-free plane stress $\boldsymbol{\sigma}(\Phi) = \operatorname{cof}(D^2 \Phi)$ ($\Phi \in C^4(\omega)$) by isotropic plane-stress Hooke's law

$$
\varepsilon_{xx} = \frac{1}{Y}(\sigma_{xx} - \nu\sigma_{yy}), \qquad \varepsilon_{yy} = \frac{1}{Y}(\sigma_{yy} - \nu\sigma_{xx}), \qquad \varepsilon_{xy} = \frac{1+\nu}{Y}\sigma_{xy}.
$$

Then the compatibility condition $\operatorname{curl}\operatorname{curl}(\boldsymbol{\varepsilon}) = -\det D^2 w + K_{\bar a}$ and transverse force equilibrium with normal load $q$ yield the **incompatible Föppl–von Kármán system**

$$
D \Delta^2 w - h [\Phi, w] = q,
$$

$$
\frac{1}{Y} \Delta^2 \Phi = -\frac{1}{2}[w, w] + K_{\bar a} = -\det D^2 w + K_{\bar a}.
$$

In particular, a stress-free in-plane state ($\Phi \equiv 0$) requires $\det D^2 w = K_{\bar a}$, matching the linearized Gaussian curvature of the graph $z = w(x, y)$ to the prescribed target Gaussian curvature $K_{\bar a}$.

## Depends on

- [Classical Föppl–von Kármán nonlinear plate equations](classical-foppl-von-karman-plate-equations.md)
- [Gauss Theorema Egregium obstruction to flat stress-free embeddings](gauss-theorema-egregium-obstruction-to-stress-free-embedding.md)
- [Saint-Venant compatibility and the linearized incompatibility tensor](saint-venant-compatibility-and-incompatibility-tensor.md)

## Proof depends on

- [Classical Föppl–von Kármán nonlinear plate equations](classical-foppl-von-karman-plate-equations.md)
- [Gauss Theorema Egregium obstruction to flat stress-free embeddings](gauss-theorema-egregium-obstruction-to-stress-free-embedding.md)
- [Saint-Venant compatibility and the linearized incompatibility tensor](saint-venant-compatibility-and-incompatibility-tensor.md)
- [Monge–Ampère bracket](monge-amp-re-bracket.md)
- [Airy stress tensor of a scalar potential](airy-stress-tensor-of-a-scalar-potential.md)
- [Airy stress tensor is divergence-free](airy-stress-tensor-is-divergence-free.md)

## Sources

- H. Liang and L. Mahadevan, "The shape of a long leaf", *Proceedings of the National Academy of Sciences* 106 (2009), 22049–22054, Eqs. (3)–(4), [doi:10.1073/pnas.0911954106](https://doi.org/10.1073/pnas.0911954106).
- M. Lewicka, L. Mahadevan, and M. R. Pakzad, "The Föppl–von Kármán equations for plates with incompatible strains", *Proceedings of the Royal Society A* 467 (2011), 402–426, Section 1 and Theorem 1.2, [doi:10.1098/rspa.2010.0138](https://doi.org/10.1098/rspa.2010.0138).
- E. Efrati, E. Sharon, and R. Kupferman, "Elastic theory of unconstrained non-Euclidean plates", *Journal of the Mechanics and Physics of Solids* 57 (2009), 762–775, Section 4, [doi:10.1016/j.jmps.2008.12.004](https://doi.org/10.1016/j.jmps.2008.12.004).
