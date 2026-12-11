# Maximum-entropy lower bound for negentropy

Matching expectations of non-quadratic test functions against a standard Gaussian yields a rigorous exponential-family lower bound on scalar negentropy via the maximum-entropy principle.

**Theorem (Cover–Thomas 2006).** Let $Y$ be a real-valued random variable with Lebesgue density $p$, zero mean, unit variance, and finite differential entropy $h(Y)$. Let $G_1, \dots, G_m : \mathbb{R} \to \mathbb{R}$ be measurable functions with finite expectations $c_k = \mathbb{E}[G_k(Y)]$. Suppose there exist real multipliers $\alpha_0, \alpha_1, \alpha_2, \beta_1, \dots, \beta_m$ such that the exponential-family density

$$
p^*(y) = \exp\!\left(\alpha_0 + \alpha_1 y + \alpha_2 y^2 + \sum_{k=1}^m \beta_k G_k(y)\right)
$$

integrates to $1$ and satisfies the moment constraints $\int y\,p^*(y)\,dy = 0$, $\int y^2\,p^*(y)\,dy = 1$, and $\int G_k(y)\,p^*(y)\,dy = c_k$ for $k = 1, \dots, m$, with $\log p^* \in L^1(p)$. Let $\phi$ be the standard normal density. Then $h(p) \le h(p^*)$, and hence

$$
J(Y) = h(\phi) - h(p) \ge h(\phi) - h(p^*) = D_{\mathrm{KL}}(p^* \| \phi) \ge 0.
$$

**Proof sketch.** Because $p$ and $p^*$ share the moments of $1, y, y^2, G_1, \dots, G_m$, $-\int p \log p^* = -\int p^* \log p^* = h(p^*)$, so $h(p^*) - h(p) = D_{\mathrm{KL}}(p \| p^*) \ge 0$, whence $J(Y) = h(\phi) - h(p) \ge h(\phi) - h(p^*) = D_{\mathrm{KL}}(p^* \| \phi) \ge 0$.

## Depends on

- [Negentropy of a continuous random vector](negentropy.md)

## Proof depends on

- [Negentropy of a continuous random vector](negentropy.md)
- [Nonnegativity and invertible affine invariance of negentropy](negentropy-nonnegativity-and-affine-invariance.md)

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Theorem 12.1.1, [doi:10.1002/047174882X](https://doi.org/10.1002/047174882X).
- A. Hyvärinen, "New approximations of differential entropy for independent component analysis and projection pursuit", *Advances in Neural Information Processing Systems* 10 (1998), 273–279, Section 4, (2)–(3), p. 275, for the converse direction only: "under some regularity conditions", the density of maximum entropy under the constraints (2) is of the form $A\exp(\sum_i a_iG_i(x))$, as Hyvärinen recalls from Cover and Thomas.
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 5.6, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
