# Brenier's polar factorization theorem for vector fields

Any non-degenerate square-integrable vector field $u \in L^2(\Omega; \mathbb{R}^d)$ on a bounded open set $\Omega \subset \mathbb{R}^d$ factors uniquely as $u = (\nabla\psi) \circ s$, where $\psi$ is a convex function and $s : \Omega \to \Omega$ preserves Lebesgue measure, generalizing matrix polar decomposition.

**Theorem (Brenier, 1991).** Let $d \ge 1$, let $\Omega \subset \mathbb{R}^d$ be a bounded open set of positive Lebesgue measure with normalized Lebesgue measure $\lambda_\Omega := |\Omega|^{-1} \mathcal{L}^d|_{\Omega}$, and let $u \in L^2(\Omega; \mathbb{R}^d)$ be a **non-degenerate** vector field, meaning that $u_\# \lambda_\Omega$ gives zero mass to every Lebesgue-null set in $\mathbb{R}^d$ (in particular, $u_\# \lambda_\Omega \ll \mathcal{L}^d$).

1. **Unique polar factorization:** There exist a convex function $\psi : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ (with $\nabla\psi$ uniquely determined $\lambda_\Omega$-a.e. on $\Omega$) and a Lebesgue-measure-preserving map $s : \Omega \to \Omega$ ($s_\# \lambda_\Omega = \lambda_\Omega$, unique $\lambda_\Omega$-a.e.) such that

$$
u(x) = (\nabla \psi)\bigl(s(x)\bigr) \qquad \text{for } \lambda_\Omega\text{-a.e. } x \in \Omega.
$$

2. **Variational characterization:** The measure-preserving factor $s$ is the unique (a.e.) minimizer of $\|u - \sigma\|_{L^2(\lambda_\Omega)}$ (equivalently, the unique maximizer of $\int_\Omega \langle u(x), \sigma(x) \rangle\, d\lambda_\Omega(x)$) over all measure-preserving maps $\sigma : \Omega \to \Omega$, and $\nabla\psi$ is the unique (a.e.) gradient of a convex function satisfying $(\nabla\psi)_\# \lambda_\Omega = u_\# \lambda_\Omega$. Moreover, $s$ equals $(\nabla \psi^*) \circ u$ $\lambda_\Omega$-a.e., where $\psi^*$ is the Fenchel conjugate of $\psi$.

## Depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Monge optimal transport problem and transport maps](monge-optimal-transport-problem.md)
- [Fenchel conjugate](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)

## Proof depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Fenchel–Moreau theorem](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)

## Sources

- Y. Brenier, [*Polar factorization and monotone rearrangement of vector-valued functions*](https://doi.org/10.1002/cpa.3160440402), Comm. Pure Appl. Math. 44(4) (1991), 375–417: Theorem 1.1 and Theorem 1.2.
- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), Graduate Studies in Mathematics 58, AMS, 2003: Chapter 3, Theorem 3.8.
