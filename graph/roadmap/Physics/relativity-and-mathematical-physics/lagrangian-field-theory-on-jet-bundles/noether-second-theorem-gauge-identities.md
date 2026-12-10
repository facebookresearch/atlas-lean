# Noether's second theorem and off-shell gauge identities

When a Lagrangian density admits an infinite-dimensional family of variational symmetries parametrized linearly by arbitrary smooth functions on the base manifold, its Euler–Lagrange expressions satisfy differential identities off shell.

Let $M \subseteq \mathbb{R}^m$ be open, let $E = M \times \mathbb{R}^r \to M$ be the trivial bundle with coordinates $(x^\mu, u^a)$, and let $\mathcal{L} = L\,\mathrm{vol}$, $\mathrm{vol} = dx^1 \wedge \dots \wedge dx^m$, be a Lagrangian density on $J^1 E$ with Euler–Lagrange expressions $\mathcal{E}_a(L)$ ($a = 1, \dots, r$). Suppose that for every compactly supported smooth parameter tuple $\epsilon = (\epsilon^1, \dots, \epsilon^p)$ in $C_c^\infty(M; \mathbb{R}^p)$, the evolutionary variation

$$
Q^a[\epsilon] = \sum_{\alpha=1}^p \sum_{|I| \le k} A^{a, I}_\alpha(j^s \phi)\, \partial_I \epsilon^\alpha
$$

(with smooth jet-dependent coefficients $A^{a, I}_\alpha$ and finite multi-index order $k \ge 0$) is a variational divergence symmetry of $\mathcal{L}$, so that $\delta_{Q[\epsilon]} S_U[\phi] = 0$ for every smooth section $\phi$ and every relatively compact open set $U \Subset M$ containing $\operatorname{supp}(\epsilon)$.

**Theorem (Noether's second theorem).** Under the hypotheses above, the Euler–Lagrange expressions satisfy the $p$ off-shell differential identities

$$
\sum_{a=1}^r \sum_{|I| \le k} (-1)^{|I|} D_I\!\left( A^{a, I}_\alpha(j^s \phi)\, \mathcal{E}_a(L)(j^2 \phi) \right) = 0, \qquad \alpha = 1, \dots, p,
$$

identically for every sufficiently smooth section $\phi$ (without assuming $\mathcal{E}_a(L)(j^2\phi) = 0$), where $D_I$ denotes the iterated total derivative along multi-index $I$.

Conversely, if coefficients $A^{a, I}_\alpha$, not all zero, satisfy the displayed identities for every section $\phi$, then for every $\epsilon \in C_c^\infty(M; \mathbb{R}^p)$ the evolutionary field $Q[\epsilon]$ of the displayed form, with these coefficients, is a variational divergence symmetry of $\mathcal{L}$.

## Depends on

- [First variation and Euler–Lagrange equations on jet bundles](lagrangian-density-and-euler-lagrange-field-equations.md)
- [Noether's first theorem for field theories](noether-first-theorem-field-theory.md)

## Proof depends on

- [First variation and Euler–Lagrange equations on jet bundles](lagrangian-density-and-euler-lagrange-field-equations.md)
- [Noether's first theorem for field theories](noether-first-theorem-field-theory.md)

## Sources

- P. J. Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Graduate Texts in Mathematics 107, Springer, 1993. https://doi.org/10.1007/978-1-4612-4350-2, Chapter 5, §5.3, Theorem 5.66 (Noether's second theorem for infinite-dimensional gauge symmetries).
- Y. Kosmann-Schwarzbach, *The Noether Theorems: Invariance and Conservation Laws in the Twentieth Century*, Springer, 2011. https://doi.org/10.1007/978-0-387-87868-3, Chapter 1 and Chapter 4 (Noether's 1918 second theorem and differential identities).
