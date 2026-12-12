# Holley-Stroock perturbation lemma

Bounded perturbations preserve logarithmic Sobolev and Poincaré inequalities, with the constant multiplied by the exponential of the oscillation of the perturbing potential.

**Theorem (Holley and Stroock).** Let $\mu$ be a probability measure on $\mathbb{R}^n$ satisfying the logarithmic Sobolev inequality

$$
\operatorname{Ent}_\mu(f^2)\le2C\int|\nabla f|^2\,d\mu
$$

for all locally Lipschitz $f$, and let $W:\mathbb{R}^n\to\mathbb{R}$ be bounded and measurable with oscillation $\operatorname{osc}(W)=\sup W-\inf W<\infty$. Let $\nu(dx)=Z^{-1}e^{-W(x)}\mu(dx)$ with $Z=\int e^{-W}d\mu$. Then $\nu$ satisfies the logarithmic Sobolev inequality with constant $C\,e^{\operatorname{osc}(W)}$. The same holds for the Poincaré inequality: if $\operatorname{Var}_\mu(f)\le C\int|\nabla f|^2d\mu$ then $\operatorname{Var}_\nu(f)\le Ce^{\operatorname{osc}(W)}\int|\nabla f|^2d\nu$.

## Expansion

Use the variational formulas $\operatorname{Ent}_\nu(g)=\inf_{t>0}\int(g\log(g/t)-g+t)\,d\nu$ and $\operatorname{Var}_\nu(f)=\inf_a\int(f-a)^2d\nu$, whose integrands are nonnegative; comparing $d\nu/d\mu\le e^{-\inf W}/Z$ in the entropy and $d\nu/d\mu\ge e^{-\sup W}/Z$ in the gradient term gives the factor $e^{\operatorname{osc}(W)}$. Pages needed: the two variational formulas with nonnegative integrands.

## Depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Proof depends on

- [Logarithmic Sobolev inequality](../../concentration-inequalities/transport-cost-inequalities/satisfies-log-sobolev.md)

## Sources

- R. Holley and D. Stroock, Logarithmic Sobolev inequalities and stochastic Ising models, Journal of Statistical Physics 46 (1987), 1159-1194, perturbation lemma, <https://doi.org/10.1007/BF01011161>
- D. Bakry, I. Gentil and M. Ledoux, Analysis and Geometry of Markov Diffusion Operators, Grundlehren der mathematischen Wissenschaften 348, Springer (2014), Chapter 5 (Logarithmic Sobolev Inequalities), <https://doi.org/10.1007/978-3-319-00227-9>
