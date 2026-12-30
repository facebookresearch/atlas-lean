# Normal equations for the best linear predictor

Let $X,Y$ be square-integrable real random variables on one probability space
with $\operatorname{Var}(X) > 0$. A linear predictor here includes an intercept.
For real $a,b$, write $R=Y-a-bX$.

The pair $(a,b)$ minimizes $E[(Y-u-vX)^2]$ over real $u,v$ if and only if
it solves the two normal equations

$$
E[R]=0,\qquad E[RX]=0.
$$

There is exactly one such pair.

## Depends on

- [Probability measure](../../probability-measures/is-probability-measure.md)
- [Expected value of a random variable](../../laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Variance of a real random variable](../../../moments/variances-and-covariances/variance-of-a-real-random-variable.md)

## Proof depends on

- [Covariance as an integral of centred real variables](../../../moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)
- [Variance as the integral of the squared deviation](../../../moments/variances-and-covariances/variance-as-the-integral-of-the-squared-deviation.md)
- [Population least-squares slope and intercept](../../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)

## Expansion

Check both directions between optimality and the normal equations for arbitrary
square-integrable variables, and the use of positive variance to determine the slope.

## Sources

The scalar normal-equation characterization is derived here.
