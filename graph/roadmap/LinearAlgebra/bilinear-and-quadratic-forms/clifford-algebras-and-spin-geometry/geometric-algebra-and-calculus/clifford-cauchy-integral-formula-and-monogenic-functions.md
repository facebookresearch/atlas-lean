# Borel–Pompeiu and Clifford Cauchy integral formulas in n dimensions

In any Euclidean dimension $n \ge 2$, the Fundamental Theorem of Geometric Calculus with the $n$-dimensional Cauchy kernel yields the Borel–Pompeiu representation formula and the Clifford Cauchy integral formula for monogenic functions.

Let $n \ge 2$, let $\Omega \subset \mathbb{R}^{n, 0}$ be a bounded open domain with $C^1$ boundary $\partial\Omega$ and outward unit normal $\hat{n} : \partial\Omega \to S^{n-1}$, and let $\omega_{n-1} = \frac{2\pi^{n/2}}{\Gamma(n/2)}$ denote the surface area of the unit sphere $S^{n-1} \subset \mathbb{R}^n$. In $C\ell(n, 0)$ (where $e_k^2 = +1$ and $\nabla = \sum_{k=1}^n e_k \partial_k$), define the **$n$-dimensional Cauchy kernel**

$$
E(x) = \frac{1}{\omega_{n-1}}\,\frac{x}{\|x\|^n} \qquad (x \in \mathbb{R}^n \setminus \{0\}),
$$

which satisfies $\nabla E(x) = E(x) \overleftarrow{\nabla} = 0$ on $\mathbb{R}^n \setminus \{0\}$ (and $\nabla E = \delta_0$ in distributions).

**Theorem (Borel–Pompeiu and Clifford Cauchy integral formula).** For every $C^1$ multivector field $F : \overline{\Omega} \to C\ell(n, 0)$ and every interior point $x_0 \in \Omega$,

$$
F(x_0) = \frac{1}{\omega_{n-1}}\oint_{\partial\Omega} \frac{x - x_0}{\|x - x_0\|^n}\,\hat{n}(x)\, F(x)\, dS(x) - \frac{1}{\omega_{n-1}}\int_\Omega \frac{x - x_0}{\|x - x_0\|^n}\,(\nabla F)(x)\, dV(x).
$$

In particular, if $F$ is **left-monogenic** on $\Omega$ ($\nabla F \equiv 0$ on $\Omega$), the volume integral vanishes and $F$ is determined throughout $\Omega$ by its boundary values via the **Clifford Cauchy integral formula**:

$$
F(x_0) = \frac{1}{\omega_{n-1}}\oint_{\partial\Omega} \frac{x - x_0}{\|x - x_0\|^n}\,\hat{n}(x)\, F(x)\, dS(x) \qquad (x_0 \in \Omega).
$$

For $x_0 \notin \overline{\Omega}$, the right-hand side of the Borel–Pompeiu formula evaluates to $0$.

## Depends on

- [Vector derivative and multivector differential identities](vector-derivative-and-multivector-differential-identities.md)
- [Directed multivector integration on vector manifolds](directed-integration-on-vector-manifolds.md)

## Proof depends on

- [Fundamental Theorem of Geometric Calculus](fundamental-theorem-of-geometric-calculus.md)
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](unification-of-green-stokes-divergence-and-cauchy-theorems.md)

## Sources

- F. Brackx, R. Delanghe, and F. Sommen, *Clifford Analysis*, Research Notes in Mathematics 76, Pitman, 1982, Ch. 2.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 6, §6.4 (p. 183).
- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 7.
