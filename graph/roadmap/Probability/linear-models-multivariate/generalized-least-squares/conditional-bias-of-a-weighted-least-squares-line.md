# Conditional bias of a weighted least-squares line in terms of secants

Let $n\ge2$, let $x_1,\ldots,x_n$ be real numbers that are not all equal and let $w_1,\ldots,w_n>0$. For a real function $m$ on a set that contains the $x_i$, and for $i<j$ with $x_i\ne x_j$, let $m_{ij}$ be the affine function that agrees with $m$ at $x_i$ and $x_j$. Put $p_{ij}=w_iw_j(x_i-x_j)^2$, and let all sums below be over the pairs $i<j$ with $x_i\ne x_j$.

1. *Fixed design.* Let $Y_1,\ldots,Y_n$ be integrable real random variables with $\mathbb E[Y_i]=m(x_i)$, and let $(\hat a,\hat b)$ minimize $\sum_iw_i(Y_i-a-bx_i)^2$. For every real $t$

    $$
    \mathbb E[\hat a+\hat b\,t]=\frac{\sum p_{ij}\,m_{ij}(t)}{\sum p_{ij}} .
    $$

    If $m$ is defined at $t$, then the bias $\mathbb E[\hat a+\hat b\,t]-m(t)$ is the mean of the numbers $m_{ij}(t)-m(t)$ with the weights $p_{ij}$, and the pairs with $x_i=t$ or $x_j=t$ contribute $0$ to its numerator.
2. *Random design.* Let $(X_1,Y_1),\ldots,(X_n,Y_n)$ be independent copies of $(X,Y)$ with $Y$ integrable. Suppose that $\Pr(X=x_i)>0$ for every $i$, and put $m(x_i)=\mathbb E[Y\mid X=x_i]$. Then the event $\{X_1=x_1,\ldots,X_n=x_n\}$ has positive probability, and conditionally on it the formula of item 1 holds for the pair $(\hat a,\hat b)$ that minimizes $\sum_iw_i(Y_i-a-bX_i)^2$.

No independence is assumed in item 1. In item 2 the weights may depend on the design, as they are fixed on the event.

## Depends on

- [The weighted least-squares line is a weighted mean of the secants through the data](weighted-least-squares-line-as-a-mean-of-secants.md)
- [Normalizing a measure on an event](../../foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)

## Proof depends on

- [The weighted least-squares line is a weighted mean of the secants through the data](weighted-least-squares-line-as-a-mean-of-secants.md), items 1 and 2
- [Independent tuples on disjoint index sets](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md), for item 2, applied to the pairs $(X_i,Y_i)$ with the block $\{i\}$ and its complement, followed by measurable functions of the two tuples (Mathlib's `ProbabilityTheory.IndepFun.comp`)
- [Expectation of a product of independent functions factors](../../laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md), for item 2

## Expansion

Look for the statement in a textbook on linear regression or on local polynomial smoothing.

## Sources

The statement and its proof are derived here.
