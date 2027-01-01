# The weighted least-squares line is a weighted mean of the secants through the data

Let $n\ge2$, let $x_1,\ldots,x_n$ be real numbers that are not all equal, let $w_1,\ldots,w_n>0$ and let $y_1,\ldots,y_n$ be real. For $i<j$ with $x_i\ne x_j$ let $\ell_{ij}$ be the affine function with $\ell_{ij}(x_i)=y_i$ and $\ell_{ij}(x_j)=y_j$, and put $p_{ij}=w_iw_j(x_i-x_j)^2$.

1. There is exactly one pair $(\hat a,\hat b)$ of real numbers that minimizes $\sum_iw_i(y_i-a-bx_i)^2$ over all real $a,b$.
2. For every real $t$

    $$
    \hat a+\hat b\,t=\frac{\sum p_{ij}\,\ell_{ij}(t)}{\sum p_{ij}},
    $$

    where both sums are over the pairs $i<j$ with $x_i\ne x_j$. All weights $p_{ij}$ in them are positive.
3. For every real $t$ the weighted mean of the numbers $y_i-\hat b(x_i-t)$ with the weights $w_i$ is $\hat a+\hat b\,t$.

So the slope $\hat b$ is the weighted mean of the slopes of the secants with the weights $p_{ij}$.

## Depends on

- [Weighted residual sum of squares](../logistic-negative-log-likelihood-convexity-gradi/generalized-linear-models/wrss.md)
- [Weighted mean](../weighted-means-and-scatter-matrices/weighted-mean.md)

## Proof depends on

- [Weighted normal equations characterize the weighted least-squares estimate](../logistic-negative-log-likelihood-convexity-gradi/generalized-linear-models/normal-eq-iff-eq-wls-closed-form.md), for item 1; the formulas for $\hat a$ and $\hat b$ follow by eliminating one unknown from the two normal equations
- [The closed form minimizes the weighted residual sum of squares](../logistic-negative-log-likelihood-convexity-gradi/generalized-linear-models/wrss-wls-closed-form-le.md), for item 1
- [Least squares and the normal equations](../../../ComputerScience/machine-learning/supervised-learning/least-squares-ridge-and-lasso-regression/rss-le-iff-normal.md), for the uniqueness in item 1

## Expansion

Look for the statement in a textbook on linear regression.

## Sources

The statement and its proof are derived here.
