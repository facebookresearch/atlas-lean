# Invariance probability is the greatest fixed point

Let $M$ be a countable [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) on $S$ with transition probabilities $P(s,t)$, and let $A\subseteq S$. Under the [path measure](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md) $\Pr_s$ from $s$, the probability

$$u_A(s)=\Pr_s\{\pi:\pi(n)\in A\text{ for every }n\ge0\}$$

is, as a function of $s$, the [greatest fixed point](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md) on the pointwise lattice $[0,1]^S$ of the monotone map

$$f\longmapsto\left(s\longmapsto\chi_A(s)\sum_{t\in S}P(s,t)f(t)\right),$$

where $\chi_A$ is the $0$–$1$ indicator of $A$.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Infinite path from a state](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/infinite-path.md)
- [Path measure of a discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [Measurability of a cylinder](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/measurable-set-cylinder.md)
- [Markov property, set-integral form](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-set-integral-shift.md)
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- I. Tkachev and A. Abate, “Characterization and computation of infinite-horizon specifications over Markov processes”, *Theoretical Computer Science* 515 (2014), pp. 1–18, [doi:10.1016/j.tcs.2013.09.032](https://doi.org/10.1016/j.tcs.2013.09.032). In the [authors’ copy](https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf): §2.1, p. 3 (general measurable state space and stochastic kernel, specialized here to a countable discrete space); §2.2, pp. 4–5 (hitting times and the invariance event), equation (2.3); §3.1, pp. 6–7 (transition and invariance operators), equation (3.5) and Remark 1 (the largest solution not exceeding $1$).
