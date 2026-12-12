# A clock guard tests an encoded counter for zero

Let $c$ be a natural-number counter and let the value of the clock $x$ be
$1-2^{-c}$. The guard $x=0$ holds if and only if $c=0$.

## Depends on

- [Dyadic clock encoding of a counter](dyadic-clock-encoding-of-a-counter.md)
- [Clock equality guards](../eq.md)

## Proof depends on

None.

## Sources

- D. Bhave, S. N. Krishna and A. Trivedi, [“On Nonlinear Prices in Timed Automata”](https://doi.org/10.4204/EPTCS.232.9), *EPTCS* 232 (2016), 65–78, §3, p. 70, the zero test following the definition of the encoding.
