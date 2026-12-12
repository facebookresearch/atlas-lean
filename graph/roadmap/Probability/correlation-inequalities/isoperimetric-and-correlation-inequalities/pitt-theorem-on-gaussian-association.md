# Pitt's theorem on association of Gaussian vectors

A Gaussian random vector is associated, meaning nondecreasing functions of it are positively correlated, if and only if all its pairwise covariances are nonnegative.

**Theorem (Pitt).** Let $X=(X_1,\dots,X_n)$ be a Gaussian random vector (with arbitrary mean). Then $X$ is associated, i.e.

$$
\operatorname{Cov}\big(f(X),g(X)\big)\ge0
$$

for all coordinatewise nondecreasing $f,g:\mathbb{R}^n\to\mathbb{R}$ with $Ef(X)^2<\infty$ and $Eg(X)^2<\infty$, if and only if $\operatorname{Cov}(X_i,X_j)\ge0$ for all $1\le i,j\le n$.

## Expansion

Necessity is immediate with $f(x)=x_i$, $g(x)=x_j$. For sufficiency, with $\Sigma$ the covariance matrix (entrywise nonnegative), use the Gaussian interpolation identity $\operatorname{Cov}(f(X),g(X))=\int_0^1\sum_{i,j}\Sigma_{ij}E[\partial_if(X)\partial_jg(X_\tau)]\,d\tau$ with $X_\tau$ a copy of $X$ correlated with it through the factor $\tau$; nonnegativity of $\Sigma_{ij}$ and of the partial derivatives of nondecreasing smooth $f,g$ gives the claim, and approximation removes smoothness. Pages needed: the Gaussian interpolation covariance identity.

## Depends on

- [Harris inequality](../harris-fkg-bk/harris-inequality/harris-inequality.md)
- [FKG inequality](../harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)

## Proof depends on

- [Harris inequality](../harris-fkg-bk/harris-inequality/harris-inequality.md)
- [FKG inequality](../harris-fkg-bk/fkg-and-holley-inequalities/fkg-inequality.md)

## Sources

- L. D. Pitt, Positively correlated normal variables are associated, Annals of Probability 10(2) (1982), 496-499, main theorem, <https://doi.org/10.1214/aop/1176993872>
