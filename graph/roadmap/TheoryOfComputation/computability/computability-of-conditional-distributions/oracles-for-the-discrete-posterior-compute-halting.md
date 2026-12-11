# Oracles for the discrete posterior must compute the halting set

For the halting-time mixture $(N,X)$, let $A\subseteq\mathbb N$ be an oracle. If $x\mapsto\Pr[N\mid X=x]$ is $A$-computable on a set of $\Pr_X$-measure greater than $5/6$, then $A$ computes $\emptyset'$, the set of indices of machines that halt on input zero. In other words, $\emptyset'\leq_{\mathrm T} A$: a program with membership queries to $A$ decides membership in $\emptyset'$.

In particular, the map is not computable on any set of $\Pr_X$-measure greater than $5/6$, and no version is $\Pr_X$-almost computable.

The oracle lower bound uses more than the assertion that the singleton probabilities are noncomputable without an oracle. The proof evaluates the singleton $N=1$ with oracle $A$ and applies the halting-decision reduction from the proof of Proposition 7.5.

## Depends on

- [The halting-time mixture](halting-time-mixture.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md)

## Proof depends on

- [Recovering halting decisions from a singleton posterior](recovering-halting-decisions-from-a-singleton-posterior.md)
- [Singleton posteriors are neither lower nor upper semicomputable](singleton-posteriors-are-not-semicomputable.md)
- [Effective evaluation of measures and kernels on open sets](effective-evaluation-on-open-sets.md)
- [Halting is undecidable](../halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §7, Corollary 7.7 and its proof (relativizing the argument of Proposition 7.5).
