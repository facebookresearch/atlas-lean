# Brascamp-Lieb variance inequality

For a strictly log-concave density, the variance of any smooth function is bounded by the integral of its gradient against the inverse Hessian of the potential: the Brascamp-Lieb inequality.

**Theorem (Brascamp and Lieb).** Let $V:\mathbb{R}^n\to\mathbb{R}$ be of class $C^2$ with $\nabla^2V(x)$ positive definite for every $x$ and $Z=\int e^{-V}dx<\infty$, and let $\mu(dx)=Z^{-1}e^{-V(x)}dx$. Then for every locally Lipschitz $f:\mathbb{R}^n\to\mathbb{R}$ with $\int f^2d\mu<\infty$,

$$
\operatorname{Var}_\mu(f)\le\int_{\mathbb{R}^n}\big\langle(\nabla^2V)^{-1}\nabla f,\nabla f\big\rangle\,d\mu .
$$

In particular, if $\nabla^2V\ge\rho I$ for some $\rho>0$, then $\mu$ satisfies the Poincaré inequality $\operatorname{Var}_\mu(f)\le\rho^{-1}\int|\nabla f|^2d\mu$.

## Expansion

Let $L=\Delta-\langle\nabla V,\nabla\rangle$, symmetric in $L^2(\mu)$. For centred $f$ solve $-Lu=f$; then $\operatorname{Var}(f)=\int\langle\nabla u,\nabla f\rangle d\mu$, and the Bochner identity $\int(Lu)^2d\mu=\int(\|\nabla^2u\|^2+\langle\nabla^2V\nabla u,\nabla u\rangle)d\mu$ gives $\int\langle\nabla^2V\nabla u,\nabla u\rangle\le\int\langle\nabla u,\nabla f\rangle$; Cauchy-Schwarz with the weight $\nabla^2V$ yields the inequality. Brascamp and Lieb's original proof derives it from the Prékopa-Leindler inequality by differentiation. Pages needed: the Bochner identity for $L$ and solvability of the Poisson equation in $L^2(\mu)$.

## Depends on

- [Prékopa–Leindler inequality](../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)

## Proof depends on

- [Prékopa–Leindler inequality](../../../Geometry/convex-geometry/convex-bodies/brunn-minkowski-and-pr-kopa-leindler-inequalitie/prekopa-leindler.md)

## Sources

- H. J. Brascamp and E. H. Lieb, On extensions of the Brunn-Minkowski and Prékopa-Leindler theorems, including inequalities for log concave functions, and with an application to the diffusion equation, Journal of Functional Analysis 22(4) (1976), 366-389, Section 4 (variance inequality for log-concave measures), <https://doi.org/10.1016/0022-1236(76)90004-5>
