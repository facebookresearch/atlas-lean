# Green-function covariance of the discrete GFF

The covariance of the zero-boundary discrete GFF equals the discrete Green's function $G_{V_0}(x, y) = (-\Delta_G|_{V_0})^{-1}(x, y)$.

Let $h$ be the zero-boundary discrete Gaussian free field on a finite connected weighted graph $G = (V, E)$ with nonempty boundary $\partial V$ and interior $V_0 = V \setminus \partial V$. Let $G_{V_0}(x, y) = (-\Delta_G|_{V_0})^{-1}(x, y)$ be the discrete Dirichlet Green's function (equivalently, the expected weighted time spent at $y$ by the continuous-time random walk started at $x$ before hitting $\partial V$). Then

$$
\operatorname{Cov}\bigl(h(x), h(y)\bigr) = G_{V_0}(x, y) \qquad \text{for all } x, y \in V_0.
$$

## Depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)

## Proof depends on

- [Discrete Gaussian free field on a finite graph with Dirichlet boundary](discrete-gaussian-free-field.md)

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 4.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.1, Definition 1.5 and Theorem 1.8.
