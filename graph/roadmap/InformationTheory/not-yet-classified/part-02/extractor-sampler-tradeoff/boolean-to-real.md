# Real-valued sampler from Boolean tests

For a finite row set and nonempty finite seed and output domains, suppose Boolean tests have bad
fraction at most $\delta\ge0$ at tolerance $e>0$. Every test into $[0,1]$ then has bad
fraction at most $\delta/e$ at tolerance $2e$, for the very same table. Neither $\delta N$
nor $\delta N/e$ needs to be integral; $\delta=0$ is allowed.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Corollary 6.24(3), p. 186: a (δ,ε) Boolean sampler yields a (δ/ε,2ε) averaging sampler; here the same finite table handles real δ≥0 and ε>0 without rounding a row count.
