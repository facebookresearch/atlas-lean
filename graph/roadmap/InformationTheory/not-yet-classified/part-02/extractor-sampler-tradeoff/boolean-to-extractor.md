# Extractor with the shifted source cap

Let a Boolean sampler with $N>0$ rows and nonempty finite seed and output domains have
failure fraction $K/N$ at tolerance $e\ge0$, where $K$ is a positive integer. Every
normalized source of atom masses at most $e/K$ then produces output distance at most $2e$.
The zero-error statement at cap zero is vacuous for normalized sources.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(2), p. 186: a (K/N,ε) Boolean sampler yields a (k+log₂(1/ε),2ε) extractor; here the shifted cap is e/K, including the vacuous cap-zero endpoint.
