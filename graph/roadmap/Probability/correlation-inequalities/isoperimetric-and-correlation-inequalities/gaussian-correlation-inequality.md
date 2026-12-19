# Gaussian correlation inequality

For every centred Gaussian measure, symmetric closed convex sets are positively correlated: the measure of their intersection is at least the product of their measures (Royen's theorem).

**Theorem (Gaussian correlation inequality; Royen).** Let $\mu$ be a centred Gaussian probability measure on $\mathbb{R}^n$, i.e. the law of a vector $X$ with $EX=0$ and some positive semidefinite covariance matrix. For all closed convex sets $K,L\subset\mathbb{R}^n$ that are symmetric about the origin ($K=-K$, $L=-L$),

$$
\mu(K\cap L)\ge\mu(K)\,\mu(L).
$$

Equivalently, for a centred Gaussian vector $(X_1,\dots,X_n)$, $1\le k<n$ and $t_1,\dots,t_n\in[0,\infty)$,

$$
P\Big(\bigcap_{i=1}^n\{|X_i|\le t_i\}\Big)\ge P\Big(\bigcap_{i=1}^k\{|X_i|\le t_i\}\Big)\,P\Big(\bigcap_{i=k+1}^n\{|X_i|\le t_i\}\Big).
$$

## Expansion

By approximation it suffices to treat $K,L$ finite intersections of symmetric slabs, which reduces to the second formulation (slabs of width zero included). Royen's proof interpolates between the covariance $C=\begin{pmatrix}C_{11}&C_{12}\\C_{21}&C_{22}\end{pmatrix}$ and $C(\tau)$ with off-diagonal blocks multiplied by $\tau\in[0,1]$, writes the probability through the Laplace transform of the multivariate gamma distribution of $(X_1^2/2,\dots,X_n^2/2)$, and shows the derivative in $\tau$ is nonnegative by expanding into a series with nonnegative coefficients. Pages needed: Gaussian vectors through their characteristic functions, gamma moment generating functions and the multivariate gamma Laplace-transform representation.

## Depends on

- [Char Fun eq of is Gaussian](../../distributions/continuous/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)

## Proof depends on

- [Char Fun eq of is Gaussian](../../distributions/continuous/multivariate-normal-distribution/char-fun-eq-of-is-gaussian.md)
- [Moment generating function of the gamma distribution](../../distributions/continuous/gamma-distribution/gamma-mgf/mgf-gamma-measure-of-lt.md)

## Sources

- R. Latała and D. Matlak, Royen's proof of the Gaussian correlation inequality, in Geometric Aspects of Functional Analysis, Lecture Notes in Mathematics 2169, Springer (2017), 265-275, Theorem 1, <https://doi.org/10.1007/978-3-319-45282-1_17>
