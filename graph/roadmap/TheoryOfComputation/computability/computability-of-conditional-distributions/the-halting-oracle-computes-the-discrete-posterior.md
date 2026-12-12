# The halting oracle computes the discrete posterior

For the halting-time mixture $(N,X)$, write $\emptyset'=\{n:M_n\text{ halts on input }0\}$. With oracle $\emptyset'$, the conditional distribution map $x\mapsto\Pr[N\mid X=x]$ is computable on a set of $\Pr_X$-measure one. The output of this computation is a probability measure on $\mathbb N$, not just the probability of one fixed outcome.

## Depends on

- [The halting-time mixture](halting-time-mixture.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md)

## Proof depends on

- [Densities of the dyadic mixture components](densities-of-the-dyadic-components.md)
- [The Bayes kernel from a conditional density](bayes-kernel-from-a-conditional-density.md)
- [Effective evaluation of measures and kernels on open sets](effective-evaluation-on-open-sets.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §7, Lemma 7.4.
