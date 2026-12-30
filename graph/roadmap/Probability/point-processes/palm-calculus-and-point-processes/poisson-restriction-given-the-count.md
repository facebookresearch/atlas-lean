# Conditional law of a Poisson restriction given the count

Let $M$ be a Poisson random measure on a measurable space $(E,\mathcal E)$ with
$\sigma$-finite intensity $\mu$. For $A\in\mathcal E$ with $m=\mu(A)<\infty$, write
$M|_A(D)=M(A\cap D)$ for $D\in\mathcal E$. Equip the space of
$\mathbb N_0\cup\{\infty\}$-valued measures on $E$ with the $\sigma$-algebra generated
by evaluation on measurable sets.

The count $M(A)$ has the Poisson law of mean $m$. For each integer $k\ge 0$ with
$\Pr(M(A)=k)>0$, the conditional law of $M|_A$ given $M(A)=k$ is the law of

$$\sum_{i=1}^k \delta_{X_i},$$

where $\delta_x$ is unit mass at $x$. For $k>0$ the points $X_1,\ldots,X_k$ are
independent with common law $D\mapsto\mu(A\cap D)/m$. For $k=0$ the sum is the zero
measure and no points are sampled. If $m=0$, only $k=0$ has positive probability.

## Depends on

- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Normalizing a measure on an event](../../foundations/conditional-expectation-and-conditioning/the-measure-conditioned-on-an-event/normalizing-a-measure-on-an-event.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Counting measure of a finite tuple of points](../poisson-point-processes/counting-measure.md)

## Proof depends on

- [Poisson point process with finite intensity](../poisson-point-processes/poisson-point-process.md)
- [Counting measure of a set as a sum of indicators](../poisson-point-processes/counting-measure-apply.md)
- [Measurability of the counting measure in the points](../poisson-point-processes/measurable-counting-measure.md)
- [Mixed binomial process is a Poisson process](../poisson-point-processes/map-apply-pi.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)

## Sources

- [P. Sousi, *Advanced Probability*, University of Cambridge lecture notes, 2 December 2011 (§7.1, pp. 71–73, Poisson parameter conventions, evaluation σ-algebra before Theorem 7.3, (7.1) and the first part of Proposition 7.4)][sousi2011advanced].

[sousi2011advanced]: https://www.statslab.cam.ac.uk/~ps422/lectures.pdf#page=71
