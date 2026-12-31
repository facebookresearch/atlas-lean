# Conditioning a finite mixture with proportional weights

Let $X$ and $Y$ be random variables with values in finite sets $I$ and $J$
with their full power sets as $\sigma$-algebras. Let $H$ be an event.
Suppose there are numbers $w_i\ge0$ with $W=\sum_{i\in I}w_i>0$ and, for
each $j$ with $\Pr(Y=j)>0$, a number $c_j>0$ such that

$$
\Pr(\{X=i\}\cap H\mid Y=j)=c_jw_i\qquad(i\in I).
$$

Then $\Pr(H)>0$ and, for every $i\in I$ and $j\in J$,

$$
\Pr(X=i,Y=j\mid H)=\frac{w_i}{W}\Pr(Y=j\mid H).
$$

Thus under conditioning on $H$, the law of $X$ has masses $w_i/W$ and
$X$ is independent of $Y$. The conditional law of $Y$ need not be its
original law.

## Depends on

- [Probability measure](../probability-measures/is-probability-measure.md)
- [Normalizing a measure on an event](the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Independent random variables](../independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Normalizing a measure on an event](the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md): clear the denominator on each positive-mass event $\{Y=j\}$ and normalize on $H$.
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): when $\Pr(Y=j)=0$, its intersections with the other events have probability zero.
- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): sum over the disjoint values of each variable.
- [Multiplying a finite sum by a constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): pull the common factor out of each finite sum.
- [Independent random variables](../independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): sum the point-mass factorization over any two subsets of the value sets.

## Expansion

Formalize the factorization without forming any conditional probability
given a zero-mass value of $Y$.

## Sources

Derived by finite additivity and normalization on an event.
