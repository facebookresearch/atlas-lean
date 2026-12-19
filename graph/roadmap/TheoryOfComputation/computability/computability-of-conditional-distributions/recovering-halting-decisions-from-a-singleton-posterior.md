# Recovering halting decisions from a singleton posterior

In the halting-time mixture $(N,X)$, let $R\subseteq[0,1]$ be measurable with $\Pr_X(R)>5/6$. Proposition 7.5 fixes a singleton $N=k$: if its normalizing denominator were lower semicomputable on $R$, an induction would decide whether each indexed machine halts. Corollary 7.7 uses this reduction relative to an oracle $A$ computing $x\mapsto\Pr[N=1\mid X=x]$ on $R$. From that singleton computation it recovers the halting decisions using $A$.

## Expansion

The reduction reads successive base-five tails of the normalizing denominator in the singleton Bayes formula, rescaled as in the proof of Proposition 7.5. The measure bound gives $R$ Lebesgue measure greater than $3/4$. At index $\ell$ the induction uses an open-set test: with oracle $A$, enumerate an open set $S$ agreeing on $R$ with the strict superlevel set at $3$ of the current tail. Run $M_\ell$ on input zero while testing whether the Lebesgue measure of $S$ exceeds $3/4$. In the halting case the simulation terminates and the measure is less than $3/4$; in the nonhalting case $S$ contains $R$ and its measure exceeds $3/4$. The induction passes from this decision to the next tail.

## Depends on

- [The halting-time mixture](halting-time-mixture.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Densities of the dyadic mixture components](densities-of-the-dyadic-components.md)
- [The Bayes kernel from a conditional density](bayes-kernel-from-a-conditional-density.md)
- [Lower evaluation of open-set mass](lower-evaluation-of-open-set-mass.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §7, proof of Proposition 7.5 (the induction on the base-five tails), and proof of Corollary 7.7 (the singleton $N=1$ and relativization).
