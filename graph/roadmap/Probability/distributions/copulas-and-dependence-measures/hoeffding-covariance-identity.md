# Hoeffding's covariance identity

The covariance of two square-integrable random variables equals the integral over the plane of the difference between their joint distribution function and the product of the marginal ones.

**Theorem (Hoeffding).** Let $X$ and $Y$ be real random variables with $EX^2<\infty$ and $EY^2<\infty$, joint distribution function $H(x,y)=P(X\le x,Y\le y)$ and marginal distribution functions $F$ and $G$. Then $H-F\otimes G$ is Lebesgue integrable on $\mathbb{R}^2$ and

$$
\operatorname{Cov}(X,Y)=\int_{\mathbb{R}}\int_{\mathbb{R}}\big(H(x,y)-F(x)G(y)\big)\,dx\,dy .
$$

Consequently, if $(X,Y)$ is positively quadrant dependent, i.e. $H\ge F\otimes G$ pointwise, then $\operatorname{Cov}(X,Y)\ge0$, with equality if and only if $X$ and $Y$ are independent.

## Expansion

Let $(X',Y')$ be an independent copy; then $2\operatorname{Cov}(X,Y)=E[(X-X')(Y-Y')]$, and the representation $a-b=\int(\mathbf 1\{b\le t\}-\mathbf 1\{a\le t\})\,dt$ applied in each coordinate, followed by Fubini's theorem (justified by square integrability), yields the formula. The equality case uses that a nonnegative continuous-from-the-right integrand with zero integral vanishes everywhere, so $H=F\otimes G$. Pages needed: the layer representation of a difference and positive quadrant dependence as a definition.

## Depends on

- [Joint law of two random variables on a rectangle](../distribution-functions/joint-law-of-two-random-variables/map-prod-mk-apply-prod.md)
- [Covariance correlation eq zero of indep Fun](../../moments/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)

## Proof depends on

- [Joint law of two random variables on a rectangle](../distribution-functions/joint-law-of-two-random-variables/map-prod-mk-apply-prod.md)
- [Covariance correlation eq zero of indep Fun](../../moments/covariance-of-random-variables/covariance-correlation-eq-zero-of-indep.md)

## Sources

- E. L. Lehmann, Some concepts of dependence, Annals of Mathematical Statistics 37(5) (1966), 1137-1153, Lemma 2, <https://doi.org/10.1214/aoms/1177699260>
