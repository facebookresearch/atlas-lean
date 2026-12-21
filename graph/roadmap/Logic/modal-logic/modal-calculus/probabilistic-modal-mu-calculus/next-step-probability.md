# Next-step probability on a discrete-time Markov chain

Let $M$ be a countable [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) with a finite set $R(s)=\{t:P(s,t)>0\}$ of successors at each state. For any set $A$ of states, let $\chi_A$ be its $0$–$1$ indicator. Under the [path measure](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md) from $s$, the next-state event has probability

$$\Pr_s\{\pi:\pi(1)\in A\}=\sum_{t\in R(s)}P(s,t)\chi_A(t).$$

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Infinite path from a state](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/infinite-path.md)
- [Path measure of a discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md)

## Proof depends on

- [Path cylinder](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/cylinder.md)
- [Measurability of a cylinder](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/measurable-set-cylinder.md)
- [Cylinder probabilities](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure-cylinder.md)
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)

## Sources

- I. Tkachev and A. Abate, “Characterization and computation of infinite-horizon specifications over Markov processes”, *Theoretical Computer Science* 515 (2014), pp. 1–18, [doi:10.1016/j.tcs.2013.09.032](https://doi.org/10.1016/j.tcs.2013.09.032). In the [authors’ copy](https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf): §2.1, p. 3, equation (2.1), and §2.2, p. 4 (the next event has probability $P(s,A)$ for a stochastic kernel; here the kernel is a finitely supported mass function).
- V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, “Automated verification techniques for probabilistic systems”, *SFM 2011*, LNCS 6659, Springer, 2011, [authors’ copy](https://www.prismmodelchecker.org/papers/sfm11.pdf), §2.2, pp. 3–4 (Definition 3: countable state spaces and cylinder formula); §6.1, Definition 13, p. 26 (path satisfaction for next).
