# Green-function covariance of the discrete GFF

The covariance of the zero-boundary discrete GFF equals the discrete Green's function $G_{V_0}(x, y) = (-\Delta_G|_{V_0})^{-1}(x, y)$.

Let $h$ be the zero-boundary discrete Gaussian free field on a finite connected weighted graph $G = (V, E)$ with nonempty boundary $\partial V$ and interior $V_0 = V \setminus \partial V$. Let $G_{V_0}(x, y) = (-\Delta_G|_{V_0})^{-1}(x, y)$ be the discrete Dirichlet Green's function (equivalently, the expected weighted time spent at $y$ by the continuous-time random walk started at $x$ before hitting $\partial V$). Then

$$
\operatorname{Cov}\bigl(h(x), h(y)\bigr) = G_{V_0}(x, y) \qquad \text{for all } x, y \in V_0.
$$

More precisely, give each edge a positive symmetric conductance and let $A=-\Delta_G|_{V_0}$ be the interior block of the negative conductance Laplacian. Suppose the law on the interior coordinates has density proportional to $\exp(-\mathcal E(\tilde h)/2)$ with respect to Lebesgue measure, where $\tilde h$ extends $h$ by zero on the boundary. For $x,y\in V_0$ the killed heat kernel entry $t\mapsto (e^{-tA})(x,y)$ is integrable on $(0,\infty)$, and

$$
\operatorname{Cov}(h(x),h(y))=A^{-1}(x,y)=\int_0^\infty (e^{-tA})(x,y)\,dt.
$$

## Expansion

The [zero-boundary discrete Gaussian free field](discrete-gaussian-free-field.md) can be defined by its Green covariance. Here the density assumption gives that covariance for any probability law with the indicated density.

## Sources

- S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related Fields 139 (2007), 521–541, [Springer](https://doi.org/10.1007/s00440-006-0050-1), Section 4.1.
- N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*, Cambridge University Press (2025/2026), [Cambridge University Press](https://doi.org/10.1017/9781009405492); numbering as in arXiv:2404.16642v2, Chapter 1, Section 1.1, Proposition 1.2(1) and (1.2), pp. 12–14, for the integrated heat kernel, Definition 1.5, p. 15, for Green covariance and Theorem 1.8, p. 17, for the density.
