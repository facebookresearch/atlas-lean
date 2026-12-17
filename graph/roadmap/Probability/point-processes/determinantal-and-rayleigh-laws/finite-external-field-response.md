# Covariance derivative of a finite exponential tilt

Let $F$ be finite and nonempty, and let $X$ have a probability law $\mu$ on $\{0,1\}^F$. Represent configurations by $x:F\to\mathrm{Fin}\,2$, interpret their coordinates as real numbers, and represent $\mu$ by nonnegative real masses satisfying $\sum_x\mu(x)=1$. For $h\in\mathbb R^F$ put

$$
Z(h)=\sum_{x\in\{0,1\}^F}\mu(x)e^{\sum_{k\in F}h_k x_k},\qquad
\mu_h(x)=\frac{\mu(x)e^{\sum_{k\in F}h_k x_k}}{Z(h)}.
$$

Write $m_i(h)=\mathbb E_h[X_i]$ and $C_{ij}(h)=\operatorname{Cov}_h(X_i,X_j)$. Here expectations are finite weighted sums, and covariance means
$C_{ij}(h)=\sum_x\mu_h(x)x_i x_j-m_i(h)m_j(h)$.
Equip $F$ with decidable equality and write $h^{j\leftarrow t}$ for $h$ with coordinate $j$ replaced by $t$. For every $h\in\mathbb R^F$ and every $i,j\in F$, the function $t\mapsto m_i(h^{j\leftarrow t})$ is differentiable at $t=h_j$, with

$$
\frac{\partial m_i}{\partial h_j}(h)=C_{ij}(h).
$$

The nonemptiness assumption is redundant once the coordinates $i,j\in F$ are given.

## Sources

- M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational Inference*, Foundations and Trends in Machine Learning 1(1–2) (2008), [doi:10.1561/2200000001](https://doi.org/10.1561/2200000001), §3.2, equations (3.5)–(3.7), pp. 39–40, and Proposition 3.1, equations (3.41a)–(3.41b), p. 62 ([authors’ copy](https://people.eecs.berkeley.edu/~jordan/papers/wainwright-jordan-fnt.pdf)). Take base measure $\mu$ and statistics $x\mapsto x_k$. The natural parameter space is all of $\mathbb R^F$, so the family is regular. The gradient of $\log Z$ gives the tilted means and its Hessian gives their covariances.
- [`finite_strongly_rayleigh_response`, first conjunct](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/StronglyRayleighDPP.lean#L132) gives the derivative statement in the strongly Rayleigh case. The finite-sum proof above applies to any $\mu$.
