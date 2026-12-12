# Singleton posteriors are neither lower nor upper semicomputable

For the halting-time mixture $(N,X)$, let $R\subseteq[0,1]$ be measurable and suppose $\Pr_X(R)>5/6$, where $\Pr_X$ is the law of $X$. For **each** $k\in\mathbb N$, the conditional probability map

$$
x\longmapsto \Pr[N=k\mid X=x]
$$

is neither lower nor upper semicomputable on $R$. Lower semicomputability on $R$ means that for every rational $q$ the set of $x\in R$ where the value exceeds $q$ is $R\cap U_q$, with $U_q$ computably enumerable open uniformly in $q$. Upper semicomputability uses values strictly below $q$ instead. The threshold is strict and concerns the observation law, not Lebesgue measure.

## Depends on

- [The halting-time mixture](halting-time-mixture.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)

## Proof depends on

- [Recovering halting decisions from a singleton posterior](recovering-halting-decisions-from-a-singleton-posterior.md)
- [Densities of the dyadic mixture components](densities-of-the-dyadic-components.md)
- [The Bayes kernel from a conditional density](bayes-kernel-from-a-conditional-density.md)
- [Effective evaluation of measures and kernels on open sets](effective-evaluation-on-open-sets.md)
- [Halting is undecidable](../halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §2.1 and §4 for semicomputability; §7, Proposition 7.5 and its proof.
