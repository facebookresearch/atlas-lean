# Advice versus union of generator ranges

Let $K$ be the number of advice values,
$D>0$ the number of seeds and $M>0$ the output alphabet size. If there are more than $K$
rows and the advice identifies every row with one-sided advantage greater than $e$, then
$(1-e)M\le(K+1)D$. This bound uses only the ability to test an arbitrary union of ranges;
it does not assert a limitation on tests restricted to small circuits.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, Proposition 7.72, pp. 266–267, and p. 269; p. 269 states k≥m−d−log₂(1/ε)−1. Here a union of K+1 row supports yields (1−ε)M≤(K+1)D when there are >K rows and all events are allowed.
