# Covariance derivative of a finite exponential tilt

Let $F$ be finite and nonempty, and let $X$ have a probability law $\mu$ on $\{0,1\}^F$. For $h\in\mathbb R^F$ put

$$
Z(h)=\sum_{x\in\{0,1\}^F}\mu(x)e^{\sum_{k\in F}h_k x_k},\qquad
\mu_h(x)=\frac{\mu(x)e^{\sum_{k\in F}h_k x_k}}{Z(h)}.
$$

Write $m_i(h)=\mathbb E_h[X_i]$ and $C_{ij}(h)=\operatorname{Cov}_h(X_i,X_j)$. For every $i,j\in F$,

$$
\frac{\partial m_i}{\partial h_j}(h)=C_{ij}(h).
$$

## Proof

The denominator is strictly positive because the original masses sum to one and every exponential weight is positive. All the sums are finite, so the numerator and denominator are smooth. Differentiating the numerator of $m_i$ with respect to $h_j$, then dividing by $Z$, gives $\mathbb E_h[X_iX_j]$. The quotient rule subtracts $m_i(h)(\partial_{h_j}Z)/Z=m_i(h)m_j(h)$, yielding the covariance. This argument does not require any dependence assumption.

## Sources

- M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational Inference*, Foundations and Trends in Machine Learning 1(1–2) (2008), [doi:10.1561/2200000001](https://doi.org/10.1561/2200000001), §3.2, equations (3.5)–(3.7), pp. 39–40, and Proposition 3.1, equations (3.41a)–(3.41b), p. 62. Take base measure $\mu$ and statistics $x\mapsto x_k$. The natural parameter space is all of $\mathbb R^F$, so the family is regular. The gradient of $\log Z$ gives the tilted means and its Hessian gives their covariances.
- [`finite_strongly_rayleigh_response`, first conjunct](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L132) gives the derivative statement in the strongly Rayleigh case. The finite-sum proof above applies to any $\mu$.
