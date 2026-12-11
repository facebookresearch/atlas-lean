# From the discrete posterior to an interval-valued output

The discrete experiment uses $N$ with $\Pr(N=n)=(4/5)5^{-n}$ for $n=0,1,\ldots$. In the proof of Theorem 7.6, $Y$ is uniform on $[0,1]$ and the index is $M=\lfloor-\log_2 Y\rfloor$ for $Y>0$. Its mass is $\Pr(M=n)=2^{-n-1}$ for $n=0,1,\ldots$. The proof specifies the conditional law of the observation $W$ given $Y$ by taking the conditional law of $X$ given $N=n$ when $M=n$.

## Expansion

The proof obligation is to pass from the discrete posterior in Lemma 7.3 and Proposition 7.5 to the posterior of the interval-valued $Y$ given $W$: justify the conditional masses of the coding intervals and the transfer of almost continuity and failure of almost computability. The two index laws above must be distinguished in this step.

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

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §5 (geometric law convention), the start of §7 (law of $N$), and the proof of Theorem 7.6 (law of $M$).
