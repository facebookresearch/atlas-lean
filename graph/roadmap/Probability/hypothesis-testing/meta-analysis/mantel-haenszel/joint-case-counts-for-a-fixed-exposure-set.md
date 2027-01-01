# Joint case counts for a fixed exposure set

Fix $M$ exposed individuals among $T\ge2$ people, where $0\le M\le T$.
Suppose the case indicators are independent, with probability $p$ of a case
among the exposed and $q$ among the others, where $0<p,q<1$. Let $A$ and $B$
count cases in the two groups, respectively. For an integer $0\le N\le T$ put

$$
\psi=\frac{p(1-q)}{q(1-p)},\qquad
c_N=\binom{T}{N}(1-p)^M(1-q)^{T-M}\left(\frac q{1-q}\right)^N.
$$

For every integer $a$ with $\max(0,N+M-T)\le a\le\min(N,M)$,

$$
\Pr(A=a,\ A+B=N)=c_N\,h(T,M,N,a)\,\psi^a,
$$

where $h$ is the hypergeometric mass function. The joint probability is
zero for all other integers $a$. The factor $c_N$ is strictly positive and
does not depend on $a$.

## Depends on

- [Independence of σ-fields, random variables and events](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Hypergeometric mass function](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric-real.md)

## Proof depends on

- [Independent random variables](../../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): multiply the probabilities of the prescribed indicator values, including the noncases.
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md): the two possible values of an indicator have total probability one.
- [Number of fixed-cardinality subsets](../../../../SetTheory/finite-sets/card-powerset-card.md): choose $a$ cases among the exposed and $N-a$ among the others.
- [Counting a finite Cartesian product](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md): a pair of choices specifies one case set.
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md): sum the masses of the disjoint configurations.
- [Marked items in a uniform random sample](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md): use the number of subsets with a prescribed intersection size, not a uniform sampling assumption on the cases.

## Expansion

Formalize the joint mass before dividing by the probability of the total,
including an empty exposure group or an empty unexposed group.

## Sources

Derived by counting the case sets in each group.
