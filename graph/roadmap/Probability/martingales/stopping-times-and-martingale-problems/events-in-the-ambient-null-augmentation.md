# Events in the ambient null augmentation

Let $(\Omega,\mathcal A,P)$ be a probability space, let $\mathcal G\subseteq\mathcal A$
be a sub-$\sigma$-algebra, and let $(\Omega,\overline{\mathcal A},\overline P)$ be
the completion of the ambient probability space. Write

$$
\mathcal N=\{N\subseteq\Omega : N\subseteq A\text{ for some }A\in\mathcal A
\text{ with }P(A)=0\}.
$$

Let $\mathcal H=\sigma(\mathcal G\cup\mathcal N)$ be the smallest $\sigma$-algebra
containing $\mathcal G$ and $\mathcal N$. Then $\mathcal H\subseteq\overline{\mathcal A}$,
and for every $E\subseteq\Omega$,

$$
E\in\mathcal H\quad\Longleftrightarrow\quad
E\mathbin{\triangle}B\in\mathcal N\text{ for some }B\in\mathcal G,
$$

where $E\mathbin{\triangle}B=(E\setminus B)\cup(B\setminus E)$. The null sets
used here come from $\mathcal A$, not just from $\mathcal G$. For the trivial
$\mathcal G=\{\varnothing,\Omega\}$, the events of $\mathcal H$ are the null sets
and their complements. If $\mathcal N=\{\varnothing\}$, then $\mathcal H=\mathcal G$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)

## Proof depends on

- [Completeness after completion](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure-is-complete.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Related topics

For conditioning on $\mathcal H$ rather than $\mathcal G$, see the augmentation clause of
[Conditional Bayes formula under an absolutely continuous change of measure](../../foundations/conditional-expectation-and-conditioning/cond-exp-bayes-density.md)
and [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md).

## Expansion

Separate closure of the class of events with representatives in $\mathcal G$
from its minimality among $\sigma$-algebras containing both families.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Chapter 1, the usual augmentation of filtrations, for the setting (not read; unverified). The lemma is derived here.
