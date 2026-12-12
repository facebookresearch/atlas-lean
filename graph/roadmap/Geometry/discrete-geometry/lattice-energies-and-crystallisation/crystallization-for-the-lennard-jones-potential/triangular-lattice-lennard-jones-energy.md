# Energy of the optimally scaled triangular lattice for the Lennard-Jones potential

For $\lambda>0$ let $\Lambda_\lambda=\bigl\{\lambda\,(j+\tfrac k2,\ \tfrac{\sqrt3}{2}k):j,k\in\mathbb Z\bigr\}\subset\mathbb R^2$, the triangular (hexagonal) lattice whose smallest nonzero vector has length $\lambda$. Its Lennard-Jones energy per particle is

$$
\varepsilon_{\mathrm{hex}}(\lambda)=\frac12\sum_{g\in\Lambda_\lambda\setminus\{0\}}V_{\mathrm{LJ}}(|g|),
$$

a series that converges absolutely because $V_{\mathrm{LJ}}(r)=O(r^{-6})$ and $6>2$. The energy of the optimally scaled triangular lattice is $e_{\mathrm{hex}}=\inf_{\lambda>0}\varepsilon_{\mathrm{hex}}(\lambda)$, with the infimum over the scale $\lambda$ only, not over other lattices.

## Depends on

- [Lennard-Jones energy of finitely many points in the plane](planar-lennard-jones-energy.md)

## Sources

- Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, arXiv:1504.01153v2 (2015), §2.5, equations (23)–(26) for the energy per particle of a Bravais lattice of a Lennard-Jones type potential, and equation (35) for the hexagonal lattice. <https://arxiv.org/abs/1504.01153v2>
