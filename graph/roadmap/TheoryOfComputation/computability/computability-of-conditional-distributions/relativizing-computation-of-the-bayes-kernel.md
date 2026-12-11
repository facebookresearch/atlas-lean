# Relativizing the computation of the Bayes kernel

The effective calculation in Proposition 9.4 starts with $\Pr$-almost computable variables $X,Y$ in computable Polish spaces $S,T$ and a set $R\subseteq S$. If the conditional density of $X$ given $Y$ is positive, bounded and computable on $R\times T$, the Bayes kernel for $Y$ given $X$ is computable on $R$.

## Expansion

Isolate the computation of the numerator and denominator in the density formula, uniformly for sets almost decidable under the law of $Y$, and the open-set test for the resulting kernel. For the continuous-density result, the proof of Proposition 3.12 in §9.2 uses this calculation **relative to an arbitrary oracle**; it does not assume the continuous density is computable without an oracle.

## Depends on

- [Almost computable random variables](almost-computable-random-variables.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)

## Proof depends on

- [The Bayes kernel from a conditional density](bayes-kernel-from-a-conditional-density.md)
- [Effective integration in the density formula](effective-integration-in-the-density-formula.md)
- [Effective evaluation of measures and kernels on open sets](effective-evaluation-on-open-sets.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §9.2, Proposition 9.4 and its proof, and the proof of Proposition 3.12 following Remark 9.5.
