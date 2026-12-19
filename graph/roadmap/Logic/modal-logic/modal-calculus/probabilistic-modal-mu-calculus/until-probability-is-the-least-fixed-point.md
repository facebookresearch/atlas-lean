# Until probability is the least fixed point

Let $M$ be a countable, finitely branching [discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md) on $S$. For two [positive-form PCTL state formulas](positive-form-pctl-with-weak-until.md) $\phi_1,\phi_2$, let $A$ and $B$ be their satisfaction sets, respectively. The function

$$s\longmapsto\Pr_s\{\pi:\pi\models\phi_1\,\mathsf U\,\phi_2\}$$

is the least fixed point of the [until probability operator](until-probability-operator.md) $F_{A,B}$ on the pointwise lattice $[0,1]^S$. Here $\Pr_s$ is the path measure from $s$.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Path measure of a discrete-time Markov chain](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/path-measure.md)
- [Positive-form PCTL with weak until on Markov chains](positive-form-pctl-with-weak-until.md)
- [The until probability operator](until-probability-operator.md)
- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md)

## Proof depends on

- [Measurability of a cylinder](../../../temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/measurable-set-cylinder.md)
- [Markov property, set-integral form](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-set-integral-shift.md)
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [The least fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- I. Tkachev and A. Abate, “Characterization and computation of infinite-horizon specifications over Markov processes”, *Theoretical Computer Science* 515 (2014), pp. 1–18, [doi:10.1016/j.tcs.2013.09.032](https://doi.org/10.1016/j.tcs.2013.09.032). In the [authors’ copy](https://www.cs.ox.ac.uk/people/alessandro.abate/publications/TA14.pdf): §2.1, p. 3 (measurable state space and stochastic kernel, including countable discrete spaces); §2.2, p. 4 (unbounded until as reach-avoid); §3.1, pp. 6–7, equations (3.2)–(3.3) and Remark 1 (least nonnegative Bellman solution).
- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, pp. 212–213 (chain and PCTL conventions), §3.2, Lemma 3, p. 215 (until clause); [authors’ extended copy](https://www.cse.chalmers.se/~piterman/publications/2015/CKP15.pdf), Appendix A, pp. 14–15 (until case of the proof of Lemma 3).
