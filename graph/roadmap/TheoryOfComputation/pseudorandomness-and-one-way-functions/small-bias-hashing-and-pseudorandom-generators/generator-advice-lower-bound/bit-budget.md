# Bit budget for finite black-box advice

Suppose $k\ge1$, the generator uses $d$
uniform seed bits and has $m$ output bits, and there are more than $2^k$ candidate rows.
If every one-sided output test of advantage greater than $e<1/4$ can identify the row with
$k$ advice bits, then $m\le d+k$. This conclusion uses all output events as tests and
does not address computationally bounded distinguishers.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.7.2, p. 269, following Proposition 7.72; the book gives k≥m−d−log₂(1/ε)−1. Here >2ᵏ rows, k≥1, ε<1/4 and unrestricted tests give m≤d+k instead.
