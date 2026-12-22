# Product construction of a Poisson random measure

Let $(S,\mathcal S,\mu)$ be a σ-finite measure space. Fix pairwise disjoint measurable sets
$S_1,S_2,\ldots$ covering $S$, with $r_j=\mu(S_j)<\infty$ for each $j$.

For every $j$ with $r_j>0$, take a Poisson count $K_j$ of mean $r_j$ and a sequence of points
$Y_{j,1},Y_{j,2},\ldots$ in $S_j$ with common distribution $\mu(\cdot\cap S_j)/r_j$.
Give all the counts and points their joint product law, so they are mutually independent.
Define a random measure $M$ by its values on $A\in\mathcal S$:

$$
M(A)=\sum_{j:\,r_j>0}\sum_{i=1}^{K_j}\mathbf 1_{\{Y_{j,i}\in A\}}.
$$

An empty sum is zero. A piece of zero mass contributes no points; if $\mu=0$ the construction
just gives the zero measure. Then $M$ is a Poisson random measure of intensity $\mu$.
In particular, disjoint measurable sets have independent counts, and for each measurable $A$
the count has Poisson law of mean $\mu(A)$ if this is finite and is almost surely infinite
otherwise.

## Depends on

- [σ-finite measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/sigma-finite.md)
- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [Product σ-algebra of a family of measurable spaces](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Measurability of the counting measure in the points](measurable-counting-measure.md)
- [Poisson sampling splits cell counts](../../distributions/discrete/poisson-laws-and-binomial-thinning/poisson-measure-bind-histogram.md)
- [Finite sums of independent Poisson variables are Poisson](../../distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure.md)
- [Continuity from below](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md), for the tails of the increasing partial counts.
- [Independent π-systems generate independent σ-algebras](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/i-indep.md)

## Sources

- P. Sousi, [*Advanced Probability*](https://www.statslab.cam.ac.uk/~ps422/lectures.pdf#page=71), University of Cambridge lecture notes, 2 December 2011, §7.1, pp. 71–73: the zero and infinite parameter conventions before Proposition 7.1, Propositions 7.1–7.2 and the existence proof of Theorem 7.3, equation (7.1) and the disjoint partition on p. 73.
