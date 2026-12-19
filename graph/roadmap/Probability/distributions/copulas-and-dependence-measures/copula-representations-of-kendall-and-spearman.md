# Copula representations of Kendall's tau and Spearman's rho

Kendall's tau and Spearman's rho of a continuous random pair depend only on its copula, through explicit integrals, and take the extreme values plus or minus one exactly at the Fréchet-Hoeffding bounds.

**Theorem.** Let $X$ and $Y$ be real random variables with continuous marginal distribution functions and copula $C$, and let $(X',Y')$ be an independent copy of $(X,Y)$. Kendall's tau $\tau=P((X-X')(Y-Y')>0)-P((X-X')(Y-Y')<0)$ and Spearman's rho $\rho_S=\operatorname{corr}(F(X),G(Y))$, where $F,G$ are the marginal distribution functions, satisfy

$$
\tau=4\int_{[0,1]^2}C(u,v)\,dC(u,v)-1,\qquad \rho_S=12\int_{[0,1]^2}C(u,v)\,du\,dv-3 .
$$

Both are invariant under strictly increasing transformations of $X$ and of $Y$, both lie in $[-1,1]$, both vanish when $X$ and $Y$ are independent, and $\tau=1$ (respectively $\rho_S=1$) if and only if $C=M_2$, while $\tau=-1$ (respectively $\rho_S=-1$) if and only if $C=W_2$.

## Expansion

Continuity of the margins allows replacing $(X,Y)$ by $(F(X),G(Y))$, whose law is $C$; then ties have probability zero and $\tau=2P((X-X')(Y-Y')>0)-1=4P(X'<X,Y'<Y)-1$, which is the integral of $C$ against $dC$. Spearman's rho is the correlation of two uniform variables, giving $12E[UV]-3$ and, by Hoeffding's identity, the integral of $C$. Extremal values use the Fréchet-Hoeffding bounds and their attainment. Pages needed: definitions of the two concordance measures and the reduction to uniform margins.

## Depends on

- [Bivariate copula](../distribution-functions/copulas/is-copula.md)
- [Sklar's theorem for continuous margins](../distribution-functions/copulas/exists-unique-is-copula-measure-real-iic.md)

## Proof depends on

- [Bivariate copula](../distribution-functions/copulas/is-copula.md)
- [Sklar's theorem for continuous margins](../distribution-functions/copulas/exists-unique-is-copula-measure-real-iic.md)
- [Probability integral transform](../distribution-functions/copulas/map-cdf-eq-uniform.md)
- [Fréchet-Hoeffding bounds for copulas](frechet-hoeffding-bounds-for-copulas.md)

## Sources

- R. B. Nelsen, An Introduction to Copulas, 2nd ed., Springer Series in Statistics, Springer (2006), Chapter 5 (Dependence), Theorems 5.1.3 and 5.1.6, <https://doi.org/10.1007/0-387-28678-0>
- B. Schweizer and E. F. Wolff, On nonparametric measures of dependence for random variables, Annals of Statistics 9(4) (1981), 879-885, main theorems, <https://doi.org/10.1214/aos/1176345528>
