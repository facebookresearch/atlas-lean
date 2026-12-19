# Viscosity tests for limits of regularized mean curvature flow

**Lemma (Evans–Spruck, Theorem 4.2, proof step 2).** Let $n\ge 1$, let $\varepsilon_k>0$ tend to zero, and suppose smooth functions $u_k$ on $\mathbb R^{n+1}\times(0,\infty)$ converge locally uniformly to $u$. Write $D_x$ and $D_x^2$ for the spatial gradient and Hessian. If each $u_k$ satisfies

$$\partial_t u_k=\operatorname{tr}(D_x^2u_k)-\frac{(D_xu_k)^{\mathsf T}(D_x^2u_k)D_xu_k}{|D_xu_k|^2+\varepsilon_k^2},$$

then $u$ satisfies the following Evans–Spruck tests. At a local maximum of $u-\phi$ for a smooth test function $\phi$, put $p=D_x\phi$ and $X=D_x^2\phi$ at the contact point. If $p\ne0$, then

$$\partial_t\phi\le \operatorname{tr}X-\frac{p^{\mathsf T}Xp}{|p|^2}.$$

If $p=0$, then there is an $\eta\in\mathbb R^{n+1}$ with $|\eta|\le1$ such that

$$\partial_t\phi\le\operatorname{tr}X-\eta^{\mathsf T}X\eta.$$

At a local minimum the inequalities reverse, with the same existential condition when $p=0$.

For a strict maximum, local uniform convergence gives nearby maxima of $u_k-\phi$. At those points the gradients and time derivatives agree, and the Hessian of $u_k$ is bounded above by that of $\phi$. If the limiting gradient is nonzero, the normalized gradients tend to $p/|p|$. Otherwise the vectors $D_x\phi/\sqrt{|D_x\phi|^2+\varepsilon_k^2}$ at the contact points have a subsequential limit in the closed unit ball. Adding a quartic term that vanishes to second order at the contact makes a non-strict maximum strict without changing the test derivatives there. The minimum argument reverses the inequalities and subtracts the quartic term.

## Depends on

- [Mean curvature of a level set](../../curvature-of-regular-level-sets/level-set-mean-curvature.md)

## Sources

- L. C. Evans and J. Spruck, [*Motion of level sets by mean curvature. I*](https://doi.org/10.4310/jdg/1214446559), J. Differential Geom. 33 (1991), 635–681, equation (4.2) and Theorem 4.2, proof step 2, equations (4.14)–(4.18), p. 656.
