# Extractor from Boolean failure counts

With nonempty finite seed and output domains, assume every Boolean event has at most $B$
bad rows at tolerance $e\ge0$. Against any source capped at $b\ge0$ the extractor error is
at most $e+bB$. This charges only source mass on bad rows and does not assume a flat source.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.3, Proposition 6.23(2), pp. 185–186: a Boolean list bound K yields error 2ε at min-entropy k+log₂(1/ε). Here the same bad-mass argument gives error e+bB for cap b and list bound B.
