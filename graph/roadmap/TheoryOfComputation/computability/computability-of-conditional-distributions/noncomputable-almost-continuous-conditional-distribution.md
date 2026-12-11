# An almost continuous conditional distribution need not be almost computable

There exist $\Pr$-almost computable random variables $W,Y$ taking values in $[0,1]$ for which the conditional distribution of $Y$ given $W$ is $\Pr_W$-almost continuous but not $\Pr_W$-almost computable. Here $\Pr$ is the fair coin product measure on the input bit sequences and $\Pr_W$ is the law of the observation $W$.

More explicitly, a regular conditional distribution map $w\mapsto\Pr[Y\mid W=w]$ takes values in the Borel probability measures on $[0,1]$, with the weak topology and their computable Prokhorov presentation. Some version is continuous on a set of $\Pr_W$-measure one, with the subspace topology; no version is computable on a set of $\Pr_W$-measure one.

## Depends on

- [Almost computable random variables](almost-computable-random-variables.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Probability measures on a Polish space form a Polish space](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [Almost computability of the halting-time observation](almost-computability-of-the-mixture.md)
- [Almost continuity of the discrete posterior](almost-continuity-of-the-discrete-posterior.md)
- [Singleton posteriors are neither lower nor upper semicomputable](singleton-posteriors-are-not-semicomputable.md)
- [From the discrete posterior to an interval-valued output](from-a-discrete-posterior-to-an-interval-posterior.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §1.5, §2.3 (Definition 2.8), §§2.4–2.5, §3.1, and §7, Theorem 7.6.
