# Gromov-Milman theorem

A Poincaré inequality with constant C implies exponential concentration of Lipschitz functions at scale sqrt(C): a spectral gap forces concentration of measure (Gromov and Milman).

**Theorem (Gromov and Milman).** There are universal constants $K,c>0$ with the following property. Let $\mu$ be a Borel probability measure on $\mathbb{R}^n$ (more generally on a Riemannian manifold or a metric measure space with a gradient) satisfying the Poincaré inequality

$$
\operatorname{Var}_\mu(g)\le C\int|\nabla g|^2\,d\mu
$$

for all locally Lipschitz $g$, with $C>0$. Then every $1$-Lipschitz function $f$ is $\mu$-integrable and

$$
\mu\Big(\Big|f-\int f\,d\mu\Big|\ge r\Big)\le K\exp\Big(-\frac{r}{c\sqrt C}\Big)\qquad\text{for all }r\ge0 .
$$

## Expansion

Apply the Poincaré inequality to $g=e^{\lambda f/2}$, using $|\nabla g|\le\frac{\lambda}{2}g$, to get $E e^{\lambda f}-(Ee^{\lambda f/2})^2\le\frac{C\lambda^2}{4}Ee^{\lambda f}$; for $\lambda<2/\sqrt C$ this gives the recursion $Ee^{\lambda f}\le(1-C\lambda^2/4)^{-1}(Ee^{\lambda f/2})^2$, iterated over $\lambda2^{-k}$ to bound the moment generating function of $f-\int f$, and Chebyshev's inequality finishes. Pages needed: the iteration lemma for the moment generating function.

## Depends on

- [Gaussian Poincaré inequality](gaussian-poincare-inequality.md)

## Proof depends on

- [Gaussian Poincaré inequality](gaussian-poincare-inequality.md)

## Sources

- M. Gromov and V. D. Milman, A topological application of the isoperimetric inequality, American Journal of Mathematics 105(4) (1983), 843-854, concentration theorem, <https://doi.org/10.2307/2374298>
- D. Bakry, I. Gentil and M. Ledoux, Analysis and Geometry of Markov Diffusion Operators, Grundlehren der mathematischen Wissenschaften 348, Springer (2014), Chapter 4 (Poincaré Inequalities), <https://doi.org/10.1007/978-3-319-00227-9>
