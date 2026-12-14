# Discrete Gaussian free field on a finite graph with zero Dirichlet boundary

On a finite connected graph $G = (V, E)$ with nonempty boundary $\partial V \subsetneq V$, the zero-boundary discrete Gaussian free field is the centered Gaussian vector on $V_0 = V \setminus \partial V$ with density proportional to $\exp(-\frac{1}{2}\mathcal{E}(h, h))$.

Let $G = (V, E)$ be a finite connected simple graph with conductance weights $c_{xy} = c_{yx} > 0$ on edges $\{x, y\} \in E$, and let $\partial V \subsetneq V$ be a nonempty boundary vertex set with interior $V_0 = V \setminus \partial V$. In the sum over all pairs, extend the edge conductances by zero off the edges. For functions $f : V \to \mathbb{R}$ vanishing on $\partial V$, define the discrete **Dirichlet energy**

$$
\mathcal{E}(f, f) := \frac{1}{2} \sum_{x, y \in V} c_{xy} (f(x) - f(y))^2 = \sum_{x \in V_0} f(x) (-\Delta_G f)(x),
$$

where, in the sum over all pairs, the edge conductances are extended by zero off the edges ($c_{xy} = 0$ when $\{x, y\} \notin E$), and $(\Delta_G f)(x) = \sum_{y \sim x} c_{xy}(f(y) - f(x))$. Because $G$ is connected and $\partial V \ne \emptyset$, the Dirichlet Laplacian $-\Delta_G|_{V_0}$ is symmetric and strictly positive definite. The **discrete Gaussian free field (DGFF)** on $G$ with zero boundary values on $\partial V$ is the centered Gaussian random vector $h = (h(x))_{x \in V}$ with $h|_{\partial V} \equiv 0$ and Lebesgue density on $\mathbb{R}^{V_0}$ proportional to $\exp(-\frac{1}{2}\mathcal{E}(h, h))$. Here the interior matrix acts by extending the field by zero, applying the negative Laplacian, and restricting back to $V_0$. Lebesgue measure on $\mathbb{R}^{V_0}$ is product Lebesgue measure; the zero extension of the interior field is centered Gaussian.

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 4.1. See [§4.1, pp. 20–21](https://arxiv.org/pdf/math/0312099#page=20) for the weighted graph, prescribed zero boundary and energy density.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.1, Definition 1.5 and Theorem 1.8. See also Proposition 1.2 and (1.7) in [§1.1, pp. 12–18](https://arxiv.org/pdf/2404.16642v2#page=12) for the interior matrix, centering and ordered-pair normalization.
