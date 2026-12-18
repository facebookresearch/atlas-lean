# Bounded-test sampler

For each real test valued in $[0,1]$, at most a $\delta$ fraction of uniformly sampled rows
exceeds the uniform mean by more than $e$. This is the upper-tail convention: it is not a bound
on the union of upper and lower failures with the same probability parameter. The source, seed
and output sets are finite.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(1),(3), p. 186: the sampler controls the fractional-test list; here failure is the strict upper tail, not a two-sided failure event with the same parameter.
