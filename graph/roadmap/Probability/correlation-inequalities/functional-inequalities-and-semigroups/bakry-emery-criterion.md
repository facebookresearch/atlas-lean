# Bakry-Émery criterion

A probability density e^{-V} whose potential has Hessian bounded below by rho > 0 satisfies the logarithmic Sobolev inequality with constant 2/rho, and hence a Poincaré inequality: the Bakry-Émery criterion.

**Theorem (Bakry and Émery).** Let $V:\mathbb{R}^n\to\mathbb{R}$ be of class $C^2$ with $\nabla^2V(x)\ge\rho I$ for all $x$, for some $\rho>0$, and let $\mu(dx)=Z^{-1}e^{-V(x)}dx$ with $Z=\int e^{-V}dx$. Then for every locally Lipschitz $f$ with $\int f^2d\mu<\infty$,

$$
\operatorname{Ent}_\mu(f^2)=\int f^2\log\frac{f^2}{\int f^2d\mu}\,d\mu\le\frac{2}{\rho}\int|\nabla f|^2\,d\mu ,
$$

and consequently $\operatorname{Var}_\mu(f)\le\rho^{-1}\int|\nabla f|^2d\mu$. More generally, the same conclusions hold for a Markov triple $(E,\mu,\Gamma)$ in the sense of Bakry, Gentil and Ledoux: a symmetric Markov diffusion semigroup $(P_t)$ with carré du champ $\Gamma$ and invariant probability measure $\mu$, ergodic in the sense that $P_tf\to\int f\,d\mu$ in $L^2(\mu)$ as $t\to\infty$, satisfying the curvature-dimension condition $CD(\rho,\infty)$, $\Gamma_2(f)\ge\rho\,\Gamma(f)$ on the standard algebra of functions.

## Expansion

With $L=\Delta-\langle\nabla V,\nabla\rangle$ and $P_t=e^{tL}$, the curvature condition gives the commutation $\sqrt{\Gamma(P_tg)}\le e^{-\rho t}P_t\sqrt{\Gamma(g)}$. For $g>0$ smooth, $\frac{d}{dt}\int P_tg\log P_tg\,d\mu=-\int\Gamma(P_tg)/P_tg\,d\mu$; ergodicity ($P_tg\to\int g\,d\mu$) is what makes the entropy at $t=\infty$ vanish, so $\operatorname{Ent}_\mu(g)=\int_0^\infty\int\Gamma(P_tg)/P_tg\,d\mu\,dt$. Bounding the integrand by $e^{-2\rho t}\int\Gamma(g)/g\,d\mu$ with the commutation and Cauchy-Schwarz gives $\operatorname{Ent}_\mu(g)\le(2\rho)^{-1}\int\Gamma(g)/g\,d\mu$, which for $g=f^2$ is the claim. In the Euclidean case strong convexity of $V$ implies the ergodicity. Pages needed: the carré du champ and $\Gamma_2$ operators, the gradient commutation lemma and the entropy dissipation identity.

## Depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)
- [Gross' logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)

## Proof depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)
- [Gross' logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/kl-div-with-density-std-gaussian-le.md)

## Sources

- D. Bakry and M. Émery, Diffusions hypercontractives, in Séminaire de Probabilités XIX, Lecture Notes in Mathematics 1123, Springer (1985), 177-206, main theorem, <https://doi.org/10.1007/BFb0075847>
- D. Bakry, I. Gentil and M. Ledoux, Analysis and Geometry of Markov Diffusion Operators, Grundlehren der mathematischen Wissenschaften 348, Springer (2014), Chapter 5 (Logarithmic Sobolev Inequalities), <https://doi.org/10.1007/978-3-319-00227-9>
