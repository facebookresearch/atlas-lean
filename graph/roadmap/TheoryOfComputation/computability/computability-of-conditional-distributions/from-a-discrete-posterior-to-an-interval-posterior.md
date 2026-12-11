# From the discrete posterior to an interval-valued output

The last step of the proof of Theorem 7.6 concerns two interval-valued variables, rather than the natural-valued $N$ and the interval-valued $X$. The proof uses a uniform $Y$ on $[0,1]$, partitions the interval by an index $M$, and specifies the law of an observation $W$ given $Y$ through the conditional law of $X$ given the corresponding index.

## Expansion

The proof obligation is the passage between the two conditional distributions: identify the conditional masses of the coding intervals and justify how almost continuity and failure of almost computability pass to the interval-valued construction. Lemma 7.3 and Proposition 7.5 concern the discrete posterior.

## Depends on

- [The halting-time mixture](halting-time-mixture.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Almost computable random variables](almost-computable-random-variables.md)
- [Computable Borel probability measures](computable-borel-probability-measures.md)

## Proof depends on

- [Almost computability of the halting-time observation](almost-computability-of-the-mixture.md)
- [Almost continuity of the discrete posterior](almost-continuity-of-the-discrete-posterior.md)
- [Singleton posteriors are neither lower nor upper semicomputable](singleton-posteriors-are-not-semicomputable.md)

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §7, proof of Theorem 7.6.
